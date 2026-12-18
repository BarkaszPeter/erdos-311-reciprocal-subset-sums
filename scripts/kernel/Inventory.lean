import Mathlib
open Lean
run_cmd do
  let h ← IO.FS.Handle.mk "mathlib-names.txt" .write
  let mut buffer := ""
  let mut count := 0
  for (n, _) in (← getEnv).constants do
    buffer := buffer ++ n.toString false ++ "\n"
    count := count + 1
    if count % 4096 == 0 then
      h.putStr buffer
      buffer := ""
  h.putStr buffer
  h.flush
  IO.println s!"Mathlib constant inventory {count}"
