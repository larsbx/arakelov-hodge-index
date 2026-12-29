# N3 · Conditional Weil positivity

The source for the classical argument is [André Weil, *Sur les « formules
explicites » de la théorie des nombres premiers* (1952), equations (12)–(13)](https://denisevellachemla.eu/transc-Weil-1952.pdf).
The specialization used in Lean is [Alain Connes, *The Riemann Hypothesis: Past,
Present and a Letter Through Time*, §4.1, equations (10)–(11)](https://arxiv.org/html/2602.04022v1#S4.SS1).
[Connes and Consani, *The Scaling Hamiltonian*, §4, equation (4.1)](https://alainconnes.org/wp-content/uploads/scalingH.pdf#page=18)
gives the same two vanishing conditions in the symmetric normalization.

## Test class and sign

Use complex-valued $g\in C_c^\infty(\mathbb R_{>0})$ on the multiplicative group
with Haar measure $dx/x$. The transform is
$\widehat g(s)=\int_0^\infty g(x)x^{-is}\,dx/x$, and the involution is
$g^*(x)=\overline{g(x^{-1})}$. Both $\widehat g(i/2)$ and
$\widehat g(-i/2)$ must vanish. These are the two terms at the endpoints
of the completed-zeta explicit formula. The criterion quantifies over all
compact supports and every admissible complex test function.

With $t=\log x$ and $f(t)=g(e^t)$, Haar measure becomes $dt$.
The two conditions are $\int_{\mathbb R}f(t)e^{t/2}\,dt=0$ and
$\int_{\mathbb R}f(t)e^{-t/2}\,dt=0$. The cross-correlation appearing in the
code is $(f_1\star f_2^*)(t)=\int f_1(t+u)\overline{f_2(u)}\,du$.
On the transform side, the correlation has transform
$\widehat f_1(s)\overline{\widehat f_2(\overline s)}$. In particular, both
endpoint terms vanish on every cross-correlation used here.

The source criterion uses $\sum_v W_v(g\star g^*)\le 0$. The Lean definition
`W` is the negative real part of that local sum on the logarithmic side. At a
prime $p$, the code evaluates both translates $\pm m\log p$ with weight
$(\log p)e^{-m\log p/2}$ for $m\ge 1$. At the real place it uses the
$(\log(4\pi)+\gamma)h(0)$ term and the subtracted integral in equation (11).
The local weights are real and inversion symmetric. On an autocorrelation,
$h(-t)=\overline{h(t)}$, so the local sum is already real. Taking the real
part on cross terms gives the pairing for the real intersection space.

Classically, a correlation is smooth, with support contained in the difference
of the two compact supports. The prime sums are finite on this domain because
$m\log p$ must lie in a bounded interval. At the origin the numerator of the
subtracted integral is $O(t)$ and the kernel is $O(1/t)$. At infinity the
compactly supported terms vanish and the remaining integrand is $O(e^{-t})$.
The Lean interface uses Mathlib's integrals and sums. These convergence checks,
the log-coordinate correspondence, and the identification with the zero sum
belong to the analytic input. `WeilCriterion` records the exact analytic
equivalence as a proposition supplied to the theorem.

## Formal implication

`ProjectedRealization S Γ` requires a single assignment from admissible tests
to classes and the projected Gram identity with entries
$-W(f_i\star f_j^*)$ for all finite families. `finite_positivity` applies
`F1Square.Linear.kernel_negSemiDef` to the classes and reverses the sign of the
quadratic form. `functional_positivity` specializes to `Fin 1` and coefficient
`1`, which reaches every admissible test directly. This specialization uses
neither a topology on the class space nor a density or limiting argument.

`riemannHypothesis_of_realization` applies the positivity-to-RH direction of
`WeilCriterion`. Its conclusion is Mathlib's `RiemannHypothesis` on the
nontrivial zeros of `riemannZeta`. The weak-Hodge entry point supplies the strict
square and `indep_one` through `WeakF1.toF1Square` and `WeakF1.toLinear`.

The geometric obligation is to produce a weak-Hodge space and a class assignment
satisfying `ProjectedRealization` for this functional. The core finite theorem
`kernel_realizable` requires semidefiniteness as input when constructing a model.
`test/Axioms.lean` audits the definitions and the implication endpoints. The
analytic criterion and geometric realization appear as explicit theorem
parameters.
