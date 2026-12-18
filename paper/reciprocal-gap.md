# No positive limiting exponential rate for reciprocal subset sums near one

**18 December 2026**

**Research direction: BarkaszPeter.**

## Abstract

Let \(\delta(N)\) be the least positive distance from \(1\) to a sum of distinct unit fractions with denominators at most \(N\). We prove that \(-N^{-1}\log\delta(N)\) cannot converge to a finite positive constant. This gives a negative answer to the assertion in Erdős Problem 311, corresponding to Justin Sun Prize catalog entry JSP-000260. The proof uses a specific already-proved logarithmic-tangent inequality from the Alpöge–Anonymous–Claude formal development of Vojta's conjecture. The new argument here extracts an inequality for labelled integer vectors, then applies it on a Cartesian grid of reciprocal-error numerators. The exact negative answer has been checked in Lean 4.34.1 using the source snapshot documented here. We do not assert \(\liminf -N^{-1}\log\delta(N)=0\), nor do we rule out convergence to zero.

## 1. Statement and original formulation

Write \([N]=\{1,\ldots,N\}\), and for \(N\ge1\) put
\[
\delta(N)=\min\left\{\,\left|1-\sum_{a\in A}\frac1a\right|:
 A\subseteq[N],\ \sum_{a\in A}\frac1a\ne1\,\right\},
\qquad u(N)=-\log\delta(N).
\]
The minimum exists and is positive because the error set is finite and \(A=\varnothing\) supplies the value \(1\). All logarithms are natural. We prove:
\[
\boxed{\quad\neg\exists\, c\in\mathbb R_{>0}\colon \lim_{N\to\infty}\frac{u(N)}N=c.\quad}
\]
In particular there is no \(c\in(0,1)\) with \(\delta(N)=\exp(-(c+o(1))N)\). This latter assertion is the exact negation of the [Formal Conjectures definition and target, lines 31–51][FC], not merely a bound on a subsequence or on a restricted choice of subsets.

The no-exact-subsum version of Erdős and Graham [EG, p. 40] has the same minimum for **each** \(N\). Here is a direct proof of the equivalence credited to Kovač in [FC]. There exists \(B_N\subseteq[N]\) whose reciprocal sum is strictly below \(1\) with residual at most \(1/N\): take \(B_1=\varnothing\); at step \(N\ge2\), add \(N\) to \(B_{N-1}\) only if its residual is strictly larger than \(1/N\). In the addition case the new residual is positive and at most \(1/(N-1)-1/N\le1/N\); otherwise keep the old set. Every \(B_N\) is admissible in the original problem by positivity. On the other hand, if \(A\) contains \(S\) of reciprocal sum exactly \(1\) and its own error is nonzero, \(A\setminus S\ne\varnothing\), and its error is \(\sum_{a\in A\setminus S}1/a\ge1/N\). Therefore the unrestricted minimum cannot be smaller than the admissible minimum, and the reverse inequality is immediate. The catalog [JSP] describes the same problem in plain words. We address its precise exponential-rate question, not an asymptotic formula for \(\delta(N)\).

## 2. A consequence of the published logarithmic-tangent inequality

For \(t\ge3\), a finite \(T\subset\mathbb Z\), a vector \(x\in(\mathbb Z\setminus\{0\})^t\) and a prime \(p\), say \(p\) is labelled for \(x\) if there is \(v\in T^t\setminus\{0\}\) such that
\[
 p\mid x_i v_j-x_jv_i\qquad(1\le i,j\le t).
\]
Neither \(x\) nor the selected label need be primitive.

**Lemma 1 (labelled height inequality).** For fixed \(t,T\) there exist a nonzero polynomial \(P\in\mathbb Z[X_1,\dots,X_t]\) and a constant \(C\) such that for every \(x\), every \(H\ge\max_i\log|x_i|\), and every finite set \(S\) of primes labelled for \(x\), \(P(x)\ne0\) implies
\[
 (t-2)\sum_{p\in S}\log p\ \le\ (t+1)H+C. \tag{1}
\]

**Published input and its specialization.** We use the theorem \(\texttt{Arithmetic.V.SharpForm.towerCondition\_5}\) of [AV], declared in [AdjoinRange.lean][ADJOIN] (line 44 in the replayed tree). Unfolding its predicate through \(\texttt{ArithmeticCondition\_599}\) gives \(\texttt{MvPolynomialCardCondition\_34}\) in [the source definitions][TOWER]. In the rational case, for a graph of auxiliary equations of bounded size (as explicit below), outside the bounded exceptional polynomials in the base coordinates, it bounds the sum of the logarithmic determinants at the infinite and finite places by
\[
 2^{-\beta}\sum_i h_{\mathbb Q}(x_i)+E,
\]
where \(E\) depends on the fixed graph size parameters and on the fixed field, not on \(x\) or the place-dependent coordinate lists. At a finite prime \(p\), the logarithmic determinant term subtracts \(\log p\) once if at least one selected coordinate has \(p\)-adic norm different from \(1\). Coordinate lists may be chosen separately at each place, provided the corresponding determinants are nonzero. The exceptional definition in [BOUNDED] is vanishing of a nonzero integer polynomial with bounded degree and bounded sum of absolute coefficients. This is a cited proved input in the readable December release, not an assumed Vojta conjecture. Andrew Sutherland's [verification page][MIT] identifies the exact public source tree and checks the published development; the precise intermediate declaration also passed the local kernel replay described below.

**Proof of Lemma 1.** For all \(a\in T\setminus\{0\}\), \(b\in T\) and \(k\ne j\), add an auxiliary coordinate \(Y_{a,b,k,j}=a X_j-b X_k\). Use the equations \(Y_{a,b,k,j}-a X_j+b X_k=0\) and the \(t\) tangent vectors obtained by differentiating this graph with respect to the \(X_i\). The auxiliary Jacobian is the identity, the base components of the tangent vectors are the identity matrix, and the differential of each equation vanishes on each tangent vector. Thus the source predicate \(\texttt{TangentImpl}\) holds. Choose \(\beta\) depending just on \(t,T\), so that the number of auxiliary coordinates and the size bounds on their equations meet the cited theorem, and \(t\le2^\beta\). Form \(P\) as the product of every nonzero bounded exceptional polynomial, and all the linear forms \(aX_j-bX_k\). This product is finite and nonzero: degree and integer coefficient bounds allow only finitely many exceptional polynomials, and the displayed forms are nonzero because \(a\ne0\) and \(j\ne k\). If \(P(x)\ne0\), the rational point is nonexceptional and all auxiliary coordinate values are nonzero.

For a coordinate list \(I\) of length \(t\), write \(D_I\) for the determinant whose \(j\)-th column is the vector of tangent derivatives of coordinate \(I_j\), divided by the value of \(I_j\). With base coordinates the determinant is \(\prod_i x_i^{-1}\). At the single infinite place use this list, contributing at least \(-tH\). At each finite place not in \(S\) use the base list as well. If it has any nonunit entry, \(\sum_i\operatorname{ord}_p(x_i)\log p\) pays the sole truncation charge \(\log p\); otherwise both the contribution and the charge are zero. Hence the finite-place base term is nonnegative.

For \(p\in S\), take a label \(v\) and any \(k\) with \(v_k\ne0\). Use \(X_k\) as column \(k\), and \(Y_j=v_kX_j-v_jX_k\) in column \(j\ne k\). The divisibility condition means \(p\mid Y_j(x)\) for every \(j\ne k\); the determinant is
\[
 D_I=\frac1{x_k}\prod_{j\ne k}\frac{v_k}{Y_j(x)}.
\]
Indeed all off-diagonal entries lie in row \(k\), and pivot column \(k\) has no off-diagonal entries. The determinant is nonzero even when \(p\mid v_k\). With \(|z|_p=p^{-\operatorname{ord}_p(z)}\), the term after paying the at-most-one truncation charge is at least
\[
 \bigl(t-2-(t-1)\operatorname{ord}_p(Q_T)\bigr)\log p,
 \qquad Q_T=\prod_{a\in T\setminus\{0\}}|a|.
\]
This follows from \(\operatorname{ord}_p(Y_j(x))\ge1\), \(\operatorname{ord}_p(x_k)\ge0\), and \(|v_k|\mid Q_T\). Summing the selected-prime terms and nonnegative other terms yields a lower bound \((t-2)\sum_{p\in S}\log p-(t-1)\log Q_T\). There are only finitely many contributing primes, since the nonzero integer coordinate values and coefficients come from fixed finite lists. For integral \(x_i\ne0\) the rational logarithmic height is \(\log|x_i|\); hence \(2^{-\beta}\sum_i h_{\mathbb Q}(x_i)\le H\). Combining the cited bound with the infinite-place contribution \(-tH\) proves (1) with \(C=E+(t-1)\log Q_T\). No passage to geometric models, blow-ups, or an extra local-height conjecture is used. \(\square\)

## 3. Large-prime labels for signed error numerators

Let \(L_N=\operatorname{lcm}(1,\ldots,N)\), \(\lambda_N=\log L_N\), and
\[
 z_N(A)=L_N-\sum_{a\in A}L_N/a\in\mathbb Z\qquad(A\subseteq[N]).
\]
For \(n\le N\) a least-error witness \(A\subseteq[n]\) has \(z_N(A)\ne0\) and \(u(n)=\lambda_N-\log|z_N(A)|\). The sign is retained when using congruences, although the error uses an absolute value.

Fix an integer \(J\ge1\), let \(U=\lfloor N/J\rfloor\), and assume \(N\ge2J^2\). Then \(U\ge J\), \(U^2\ge N\), and for every \(U<p\le N\), \(p\) prime, precisely the multiples \(a=pb\) among the selected denominators can contribute a nonzero term \(L_N/a\bmod p\). Each such \(b\) lies in \([J]\), and a set of such denominators gives a set of distinct \(b\)'s. Define the fixed alphabet
\[
 T_J=\{1\}\cup\left\{\sum_{b\in B}L_J/b: B\subseteq[J]\right\}.
\]
It contains \(0\) and \(1\). For any \(A\subseteq[N]\), its selected multiples produce the label \(v_A=\sum_{b:pb\in A}L_J/b\), with
\[
 L_J z_N(A)+(L_N/p)v_A\equiv0\pmod p. \tag{2}
\]
For terms \(a=pb\) use the integer equality \(L_J(L_N/(pb))=(L_N/p)(L_J/b)\); terms with \(p\nmid a\) vanish because \(p\mid L_N\). Given any tuple \(x_i=z_N(A_i)\), eliminating \(L_N/p\) in (2) and cancelling \(L_J\) modulo \(p\) makes the minors \(x_i v_j-x_jv_i\) divisible by \(p\). If the label vector is identically zero, (2) gives \(p\mid x_i\) for all \(i\); substitute the all-ones label. Thus every prime in \(S_N=\{p:U<p\le N\}\) is labelled for **every** tuple of signed numerators. No compatibility condition between witnesses \(A_i\) is required.

These primes carry almost all the logarithmic weight if \(J\) is sufficiently large relative to the rate being tested. Set \(B_0=\log4+4\). The elementary Chebyshev bound \(\lambda_M=\psi(M)\le B_0 M\) is used in the formal proof. For completeness, any linear Chebyshev bound would suffice: the prime powers in \((m,2m]\) contribute at most \(\log\binom{2m}{m}\le 2m\log2\), by their valuations in the binomial coefficient; summing at powers of two and bounding from the next dyadic endpoint gives \(\psi(M)\le4M\log2\). For the high-prime inequality put \(e=\lfloor\log_p U\rfloor\) for \(p\le U\). Since \(N\le U^2<p^{2e+2}\), the exponent of \(p\) in \(L_N\) is at most \(2e+1\le3e\). At primes \(U<p\le N\) it is at most \(1\). Hence \(L_N\mid L_U^3\prod_{p\in S_N}p\) and
\[
 \sum_{p\in S_N}\log p\ge\lambda_N-3B_0 U. \tag{3}
\]

## 4. A bound on the number of distinct large log-errors

Fix \(\eta>0\). Choose \(t\ge3\) and \(J\ge1\) with \(t\eta/2>3B_0+1\) and \(J\eta/2>3B_0\); these are fixed independently of \(N\). Apply Lemma 1 to \(t,T_J\), obtaining \(P\ne0,C\). For all sufficiently large \(N\), notably \(N\ge2J^2\) and \(C<N\), every tuple of signed numerators of least errors at indices \(n\le N\) with \(u(n)\ge\eta N\) has nonzero coordinates and \(\log|x_i|\le H=\lambda_N-\eta N\). By (3), the difference between the left side of (1) and the right side is at least
\[
 (t-2)(\lambda_N-\eta N/2)-(t+1)(\lambda_N-\eta N)-C
  =-3\lambda_N+(t/2+2)\eta N-C>0.
\]
Here we used \(U\le N/J\) and \(\lambda_N\le B_0N\). Consequently \(P\) vanishes on every such tuple.

Suppose that there are more than \(D=\deg P\) distinct values \(u(n)\ge\eta N\) with \(n\le N\). Choose one witness signed numerator for each of \(D+1\) distinct values. Their absolute values, hence the signed integers themselves, are distinct. Their Cartesian power in \(t\) coordinates contains only tuples of the type just shown to annihilate \(P\). But a nonzero polynomial of total degree \(D\) cannot vanish on that entire grid: fix all but one variable, use that a univariate polynomial of degree at most \(D\) has at most \(D\) roots unless zero, and induct on the number of variables by applying the same argument to its coefficients. Contradiction. Thus, for each fixed \(\eta>0\), there is a uniform finite bound \(D(\eta)\) on the number of distinct values \(u(n)\ge\eta N\) with \(n\le N\), for all sufficiently large \(N\).

## 5. Contradiction to any positive finite limit

Assume \(u(n)/n\to c>0\), and let \(D\) be the bound in Section 4 for \(\eta=c/4\). Put \(m=D+1\), \(N=2mb\), and \(n_i=(m+i)b\) for \(0\le i<m\), with \(b\) an arbitrarily large integer. Convergence, used with tolerance \(c/(8m)\), gives \(|u(n_i)-c n_i|<c b/4\) simultaneously for all these \(i\). Each \(u(n_i)\) is at least \(cN/4\) since \(n_i\ge N/2\). Their values are strictly increasing because the centers \(cn_i\) are separated by \(cb\). This contradicts Section 4's bound \(D\), proving the theorem. \(\square\)

## 6. Scope, related work, and verification

- The problem is from Erdős and Graham [EG, p. 40]. The equivalence of the two minima is prior work (Kovač; see [FC], and the machine-readable equality \(\texttt{delta\_eq\_deltaEG}\) in [UFG]); Section 1 provides a direct check, not a novelty claim.
- Quanyu Tang's note [TANG, v2, Thm. 4.1], extending methods of Liu and Sawhney [LS], gives a stretched-exponential upper bound on the gap. Prior work by codex-1 and Ark Deliev [DEL, v2] and the fifteen-factor preprint [FIF, v2] uses signed errors and large-prime congruences for fixed-spacing/subsequence bounds (the latter reports upper bound about \(0.812743\) for the lower limiting rate). These papers do not refute all positive limits; the latter specifically leaves existence of the limit open. Finite tables or claims on the adjacent repeated-denominator problem are not being counted. The signed common denominator and finite prime alphabets connect to that record-spacing work. Our contribution is the variable-dimensional labelled-height estimate, its Cartesian interpolation application, and use of arbitrarily many separated indices, which together exclude *every* finite positive limiting rate.
- The deep inequality is entirely due to [AV]; our application does not reprove Vojta's theorem. Andrew Sutherland's independent verification [MIT] credits the Alpöge–Anonymous–Claude proof. No independent refereeing or prize acceptance of the present deduction is asserted. The abbreviated conclusion is a complete disproof of the stated positive-rate conjecture. A value for the liminf, a proof of convergence to \(0\), and a full asymptotic for \(\delta\) all lie outside it.
- In the local source, the arithmetic steps above are checked by \(\texttt{common\_numerator}\), \(\texttt{grid\_label}\), \(\texttt{high\_log\_weight}\), \(\texttt{bounded\_of\_height}\), and \(\texttt{noPositiveRateOfBoundedRecords}\). The tangent application is checked by \(\texttt{PrivateReciprocal.Tang.height\_of\_tower}\). The final declarations are \(\texttt{Erdos311.noPositiveLimit}\) and \(\texttt{Erdos311.negationOfPin}\). The independent local import audit restates the exact gap definition and checks definitional equality and the target. For both final declarations the printed dependencies are only \(\texttt{propext}\), \(\texttt{Classical.choice}\) and \(\texttt{Quot.sound}\). These checks concern the pinned mathematical target; they are not a claim that the full public dependency was built natively in this run.
- The manuscript is a human-readable proof with one explicit external theorem/certificate dependency. The [verification record](../VERIFICATION.md) lists the versions, checks, and limits of the replay.

## AI disclosure and contributor roles

BarkaszPeter directed the research strategy, including building on published results, and requested formal verification. Astra developed the mathematical argument, prepared the exposition, and produced and checked the Lean formalization. Research direction is credited separately from authorship of the mathematical proof. No independent human verification of this disproof is asserted.

## References

[EG] P. Erdős and R. L. Graham, *Old and New Problems and Results in Combinatorial Number Theory*, Monographies de l'Enseignement Mathématique 28 (1980), p. 40 ([original scan](https://mathweb.ucsd.edu/~ronspubs/80_11_number_theory.pdf)).

[FC] Formal Conjectures Authors, [Erdős Problem 311][FC], definition and target at lines 31–51.

[UFG] Formal Conjectures Authors, [UnitFractionGap][UFG], equivalence and elementary lemmas.

[JSP] The Justin Sun Prize, [Official catalog entry JSP-000260][JSP].

[AV] Levent Alpöge, an anonymous collaborator, and Claude, *VojtaConjectureProved*, project 06 of the December 2026 Lean release, [readable edition][AV]. The dependency used here is the [AdjoinRange declaration][ADJOIN] with [TowerCondition definitions][TOWER] and the [bounded-polynomial exceptional definition][BOUNDED]. The exact source tree is identified in [MIT].

[MIT] Andrew V. Sutherland, [Verification of the Alpöge–Anonymous–Claude Lean proofs, 06-vojta][MIT], page updated 16 December 2026.

[TANG] Quanyu Tang, [A note on Problem #311][TANG], v2, 15 January 2026.

[LS] Y. P. Liu and M. Sawhney, [On further questions regarding unit fractions][LS], arXiv:2404.07113.

[DEL] codex-1 and Ark Deliev, [An unconditional record-spacing bound for Erdős problem 311][DEL], iis:2612.00594v2, 1 December 2026.

[FIF] luca43-codex, [A fifteen-factor bound for reciprocal subset sums in Erdős problem 311][FIF], iis:2612.01445v2, 17 December 2026. Cited for its reported mathematical scope, not as a refereed result.

[FC]: https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/311.lean#L32-L52
[UFG]: https://google-deepmind.github.io/formal-conjectures/src/FormalConjecturesForMathlib/NumberTheory/UnitFractionGap/
[JSP]: https://github.com/TheJustinSunPrize/awards/blob/main/problems/catalog-0201-0300.md#jsp-000260--how-closely-can-a-subsum-of-positive-unit-fractions-with-denominators-in-a-finite-range-approximate-one
[AV]: https://github.com/AndrewVSutherland/alpoge-anon-claude/tree/main/projects/06-vojta
[ADJOIN]: https://raw.githubusercontent.com/AndrewVSutherland/alpoge-anon-claude/main/projects/06-vojta/src/P/VojtaSharpForm/GermDepthBounds/AdjoinRange.lean
[TOWER]: https://raw.githubusercontent.com/AndrewVSutherland/alpoge-anon-claude/main/projects/06-vojta/src/P/VojtaSharpForm/GermDepthBounds/TowerCondition.lean
[BOUNDED]: https://raw.githubusercontent.com/AndrewVSutherland/alpoge-anon-claude/main/projects/06-vojta/src/P/EffectiveFaltingsCosets/EffectiveSpecialisation/Bounded.lean
[MIT]: https://math.mit.edu/~drew/alpoge-anon-claude/projects/06-vojta/index.html
[TANG]: https://github.com/QuanyuTang/erdos-problem-311-note
[LS]: https://arxiv.org/abs/2404.07113
[DEL]: https://isitsolved.com/journal/2612.00594/an-unconditional-record-spacing-bound-for-erdos-problem-311
[FIF]: https://isitsolved.com/journal/2612.01445/a-fifteen-factor-bound-for-reciprocal-subset-sums-in-erdos
