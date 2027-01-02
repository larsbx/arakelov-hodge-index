# What changes at the first prime return?

Let $y$ be the first $N$ ordinary moments of a row $f$ on $I=[a,a+b]$.
The monomial Gram matrix $G$ has entry $G_{ij}=\int_I t^{i+j}\,dt$.
It is positive definite for $b>0$. The polynomial with coefficients
$G^{-1}y$ has the same moments as $f$, and its squared mass is
$y^{\mathsf T}G^{-1}y$. Every other representative has at least that much mass.

[InverseGram.lean](../ArakelovHodge/InverseGram.lean) proves the mass bound and
the formula for the entries of $G$. For a valid cutoff $c$ it carries the
bound through the fibre infimum $q$:

\[
\begin{aligned}
q(y) &\ge \tfrac18 y^{\mathsf T}G^{-1}y &&(b\le1/64),\\
q(y) &\ge y^{\mathsf T}G^{-1}y-P_c(f,f) &&(b>0).
\end{aligned}
\]

The correction $P_c(f,f)$ depends only on $y$. The second inequality
is unconditional and includes overlapping supports and prime returns.
Its right-hand side can be negative. The inverse-Gram quantity is unchanged
by an invertible change of polynomial basis when the moments and Gram
matrix both change with it.

## How to spend a smaller residual allowance

For a finite set of lifts $L_i$, suppose a continuous function $g_i$
represents $J(K,L_i)$ on the moment kernel as $\int_I f_K g_i$.
Subtract a polynomial $p_i$ below the cutoff degree. It pairs to zero
with $f_K$. Put $r_i=g_i-p_i$ and $R_{ij}=\int_I r_i r_j$.
[JointResidual.lean](../ArakelovHodge/JointResidual.lean) proves

\[
J\bigl(K,\textstyle\sum_i x_i L_i\bigr)^2
\le M(K)x^{\mathsf T}R x.
\]

The checked lower bound on the selected fibre is
$Q(\sum_i x_i L_i)-x^{\mathsf T}Rx$, using
[the exact residual test](n6-moments.md#how-to-check-a-proposed-lower-bound).
A strip-wide certificate needs lifts spanning the full moment space
and rigorous entry enclosures. The off-diagonal terms preserve cancellation
between the responses. Taking an orthogonal projection onto the allowed
polynomials minimizes their squared remainder in the positive $L^2$ metric.

## What the benchmark measures

[FirstPrimeReturn.lean](../ArakelovHodge/FirstPrimeReturn.lean) proves that the
mixed prime sum vanishes below $\log 2$, and below $\log 3$ it consists only of
the shifts $\pm\log 2$. For a lift $L$ their joint response is
$w(f_L(t-\log 2)+f_L(t+\log 2))$, with $w=\log 2/\sqrt 2$.
When $\log 2<b<2\log 2$, the response is supported in two disjoint edge
intervals of length $b-\log 2$ each.

The trial rows on $[0,b]$ are $16s^2(1-s)^2$ and
$(2s-1)16s^2(1-s)^2$, with $s=t/b$ and zero extension.
Both rows are $C^1$. Their responses have opposite reflection parity,
so the joint prime Gram matrix is diagonal. If $\delta=1-(\log 2)/b$,
each diagonal entry is exactly $2bw^2\int_0^\delta \phi_i(s)^2\,ds$.
The benchmark uses exact rational arithmetic to bound this expression
from above, integrating the squared polynomials and substituting rational
bounds on $\log 2$ in the outer factor and endpoint. The uniform
comparison uses $b$ times the sum of the squared peak bounds. The edge
comparison uses $2(b-\log 2)$ in place of $b$.

| Width | Prime return | Uniform upper bound | Edge upper bound | Joint upper bound |
| --- | --- | ---: | ---: | ---: |
| $69/100$ | Absent | 0 | 0 | 0 |
| $693/1000$ | Absent | 0 | 0 | 0 |
| $694/1000$ | Present | $1.94644\cdot10^{-10}$ | $4.78376\cdot10^{-13}$ | $4.76419\cdot10^{-14}$ |
| $7/10$ | Present | $7.90813\cdot10^{-7}$ | $1.54837\cdot10^{-8}$ | $1.49848\cdot10^{-9}$ |

The table rounds for display. The [finite selector](../benchmarks/first-return.py)
tries uniform, edge, then joint, each at 32, 40, 48 and 56 bits, and verifies that
the dyadic rounded upper allowance fits the input budget. The
[exact selections](../benchmarks/first-return.csv) include these controls:

- At $694/1000$, a budget of $10^{-13}$ first passes with the 48-bit joint
  certificate on attempt 11. At $10^{-11}$ the 40-bit edge certificate
  passes on attempt 6.
- At $7/10$, a budget of $10^{-8}$ first passes with the 32-bit joint
  certificate on attempt 9. The joint prime allowance before rounding is
  about 528 times smaller than the uniform allowance.
- Below the first return a zero budget passes on the first attempt. Above
  it a zero budget exhausts the menu and returns `unknown`.

The [full-response diagnostic](../benchmarks/full-response.py) also includes
the ruling and Archimedean contributions. The
[results](../benchmarks/full-response.csv) show numerical convergence on the
two trial columns with quadrature orders 24 and 48 and polynomial probe degrees
0, 2, 4 and 8. These floating-point computations supply candidates. They carry
no rigorous analytic enclosure and certify no strip sign. The prime benchmark
checks the arithmetic of a single analytically isolated contribution.
The Lean declarations check the first-return decomposition and residual
inequality. The exact finite selector is implemented in Python.

Run the exact replay with `python3 benchmarks/first-return.py`. Run the
numerical diagnostic with `python3 benchmarks/full-response.py` and NumPy.
See [the N6 roadmap](n6.md#aec-research-roadmap) for the next proof obligations.

The [full-response follow-up](n6-full-response.md) gives the moment-spanning
lifts and the exact bounded-interval enclosure target.

The [33-moment logarithmic comparison](n6-full-response.md#a-rational-comparison-at-width-710)
uses two exact rational parity boxes at width $7/10$. It changes the
certificate witness from compact packet responses to a lower comparison
on shifted Legendre coordinates. The exact polynomial arithmetic and
the Lean Gram-box decisions can be replayed independently.

### Evidence for the fixed comparison

| Item | Accounting |
| --- | --- |
| Input | Width 7/10 at the origin, 33 ordinary moments, physical Lebesgue measure |
| Search | One supplied witness, replayed directly. No minimal cutoff, minimal cost or search-attempt claim. |
| Analytic envelope | Kernel error at most $10^{-6}$, edge coefficient $491/1000$, 100 mesh cells |
| High space | Mesh floor $643/5000$ after the regular charge, gap rounded down to $1/10$ |
| Box arithmetic | 42 fractional bits for centres, factors and radii, 17 even and 16 odd coordinates |
| Reserve | $1/100000$ in the Gram reconstruction. The error test spends this reserve, so it does not give that spectral margin. |
| Size | 545 ordered entries each for centres, radii and factors. The Gram file uses 32,866 UTF-8 bytes. The additional exact triangles store 153 even and 136 odd entries. The replay reports both source sizes separately. |
| Column evidence | [N6Data.lean](../ArakelovHodge/N6Data.lean) adds 343,485 UTF-8 bytes, including both common denominators and 33 rows each for basis, edge charge, interior response and polynomial subtraction. The independent replay regenerates all four tables byte for byte. |
| Controls | Symmetry, normalization, parity, enclosure and one shifted diagonal centre in each block |
| Scope | Three narrower widths by restriction and translation. No additional search attempts or independent certificates. |

The submitted rational triangles are part of the witness cost. The checker recomputes every triangle entry by projection subtraction and three-cell integration before accepting the values. No arithmetic result from the Python process is imported as an axiom.

The [analytic derivation](n6-full-response.md#identifying-the-blocks-by-exact-integration)
and the independent rational replay use the full joint Gram. The earlier
two-column AEC menu, its attempt counts, and its budget refusals are
unchanged. [The Lean specialization](../ArakelovHodge/N6Signs.lean) uses
one certificate to prove nonnegativity at every translate through width
$7/10$. The kernel checks all 545 ordered entries. Python checks 289 by
symmetry and runs the altered-centre controls. The zero mixed entries
follow from reflection. No strict margin or global positivity follows.
