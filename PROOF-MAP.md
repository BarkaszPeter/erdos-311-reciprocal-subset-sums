# Technical review map

## Exact assertion

[`StatementCheck.original_exact`](StatementCheck.lean#L12) proves the negation
of the problem's existential asymptotic statement, not an upper bound on a
threshold parameter. The public delta definition is restated at line 7 and
checked by `rfl` at line 10. The solution uses no conjectural argument in
[`Erdos311.negationOfPin`](Solution.lean#L1153); the helper at line 1109 still
takes a height input and is not the final claim.

## Mathematical dependencies within the package

1. [Record amplification](Solution.lean#L18) rules out a positive finite
   rate whenever the number of distinct suitably large logarithmic errors
   among indices at most N is uniformly bounded. It samples spaced indices
   in the upper half of a large interval.
2. [Bounded records from height](Solution.lean#L563): make the reciprocal
   subset errors integral by multiplication by lcm(1,...,N). At high primes
   only small multiples can contribute to the labels; the allowed coefficient
   set is finite for a fixed choice of the high-prime threshold. The prime
   weights and an interpolation argument contradict a Cartesian set of
   too many distinct admissible values. The named input is
   [RationalHeightBound](Solution.lean#L508), and the assembled implication is
   [exactDisproofOfHeight](Solution.lean#L610).
3. [Tangent chart](Solution.lean#L675) replaces projective ratios by linear
   forms and verifies the defining equations and tangent basis. The
   [avoidance polynomial](Solution.lean#L725) includes the exceptional and the
   auxiliary nonvanishing conditions in one product.
4. [Finite](Solution.lean#L1016), [archimedean](Solution.lean#L1030), and
   [height](Solution.lean#L1056) estimates verify the rational instance of the
   named upstream inequality, including finite-place labels, the fixed pivot
   cost and the normalization in the product formula. See
   [height_of_sharp](Solution.lean#L1073) and
   [height_of_tower](Solution.lean#L1100).
5. [Verified height input](Solution.lean#L1135) applies that implication to
   the actual named public theorem, `Arithmetic.V.SharpForm.towerCondition_5`.
   [noPositiveLimit](Solution.lean#L1143) is the broader auxiliary result;
   [negationOfPin](Solution.lean#L1153) is the exact requested target.

The offline method uses the same solution body, with `PublicSharp` as a
generated bridge to the public proof export's locally kernel-replayed slice.
The native source method resolves `PublicSharp` directly to the pinned source
module. These methods have deliberately separate verification receipts.