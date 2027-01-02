# What a full strip certificate must enclose

The first-return benchmark in [N6 #17](n6-aec.md) measures the prime response.
A strip sign proof must also include the Archimedean and ruling terms and
must cover all retained moments. The two trial columns in that benchmark
do not form a basis for the general cutoff.

## The response is unconditional

For a lift $G$ put $g(t)=\operatorname{row}(G)(t)$. For $b<\log 3$ and rows
supported in a common strip, the full mixed form is integration against a
single continuous response in the first row. Its terms are

- the two ruling responses,
- the Archimedean constant and regularized integral applied to
  $x\mapsto g(t-x)$,
- the first-prime response, supported at the edges when the return is active.

[FullStripResponse.lean](../ArakelovHodge/FullStripResponse.lean) proves the
identity by an integrable bound uniform in $t$. It also eliminates the
infinite integration region. For $t\in[a,a+b]$ the shifts beyond $b$ vanish,
and the exterior coefficient of $g(t)$ is
$\log(1-e^{-b})-\log(1+e^{-b})$. Only the integral over $[0,b]$ needs a
numerical enclosure. The cancellation at zero stays inside that integral.

## Exactly which matrix can certify a sign?

[FirstReturnCertificate.lean](../ArakelovHodge/FirstReturnCertificate.lean)
takes the existing bump packets and inverts their weighted moment map.
The $i$-th normalized lift has moment vector equal to the $i$-th coordinate
vector. This covers every fibre of the cutoff on the strip.

For each lift choose a polynomial $p_i$ of degree below the cutoff. Let
$r_i$ be the full response minus that polynomial. The joint residual
allowance for a vector $x$ is $x^\mathsf{T}R x$, where
$R_{ij}=\int_I r_i r_j$. The polynomial contribution vanishes on the
moment kernel. The exact residual theorem then bounds the drop from the
selected representative to the fibre infimum.

In [JointResidual.lean](../ArakelovHodge/JointResidual.lean), a model $u_i$
within $\epsilon_i$ of each $r_i$ gives the rigorous upper form
\[
(1+\eta)\,x^\mathsf{T}\operatorname{Gram}(u)x+
(1+\eta^{-1})\,b\Bigl(\sum_i\epsilon_i^2\Bigr)\|x\|_2^2
\qquad(\eta>0).
\]
The Gram of the model retains correlations. The second term accounts for
the pointwise approximation errors.

The sign follows if a rational box certifies that the lift matrix with
the joint allowance subtracted is positive semidefinite. The two-column benchmark illustrates this
criterion. For the proof below we use a lower comparison on a full
33-dimensional polynomial space. Translation leaves the defect unchanged
and restriction preserves nonnegativity, so one certificate at the origin
for width $7/10$ covers all four controls.

## A rational comparison at width 7/10

Write $I=[a,a+b]$, $z=2(t-a)/b-1$, and $b=7/10$. The
logarithmic-energy comparison form consists of

- the energy $\frac14\iint_{I^2}(f(t)-f(s))^2/|t-s|\,dt\,ds$,
- the multiplication potential
  $-1.3655+\sum_{j=1}^{12}z^{2j}/(2j)-(491/1000)\mathbf 1_{|z|>49/50}$,
- convolution with the degree-ten kernel in the replay.

The target regular kernel is
$2\cosh(x/2)-e^{x/2}/(2\sinh x)+1/(2x)$. Its singular terms cancel
before the Taylor estimate. The Archimedean tail and the exterior
part of the singular energy give
$-\log(\pi b)-\gamma-\frac12\log(1-z^2)$. A uniform kernel error of
$10^{-6}$ costs at most $b\,10^{-6}$ times the square mass.
The two prime edges at distance $b-\log 2$ fit inside the rational
edges. The bound $2uv\le u^2+v^2$ charges their square mass times
$(\log 2)/\sqrt2$.

The exact rational replay uses the first 33 shifted Legendre polynomials
as ordinary moment coordinates. The singular divided-difference
operator preserves polynomial degree. Its symmetry gives energy
eigenvalues $H_j$ and cancels the singular mixed term between the
polynomial lift and its orthogonal complement. On the complement, a
degree-32 polynomial minorant for $1/|t-s|$ has zero convolution term.
A rational mesh bound on the remaining row potential gives a
high-moment lower bound $1/10$. Completing the square subtracts ten
times the Gram matrix of the projected joint response. The entries
are computed in $\mathbb Q$ using the three cells separated by the
rational edges.

The two parity blocks have sizes 17 and 16. The replay constructs Gram
boxes with a diagonal reserve of $1/100000$.
[FirstReturnArithmetic.lean](../ArakelovHodge/FirstReturnArithmetic.lean)
checks both boxes via the Lean kernel. The calculations below explain how the analytic forms enter the boxes.

## From the actual defect to the comparison

Set $b=7/10$, $D=b/2$, $I=[0,b]$ and $z=t/D-1$. Extend the smooth
strip row $f$ by zero. For $0<t<b$, let
\[
S_t(s)=\frac{f(s)-f(t)}{2|t-s|}
 + f(s)\left(\frac{e^{|t-s|/2}}{e^{|t-s|}-e^{-|t-s|}}
              -\frac1{2|t-s|}\right).
\]
The divided difference is bounded by half the Lipschitz constant.
The bracket is bounded off the diagonal by the regular-kernel estimate.
Values on the diagonal are immaterial. After the scalar cancellation
in `arch_scalar_split`, the Archimedean response is
$(\log(2\pi b)+\gamma) f(t)+\int_{t-b}^{t+b} S_t(s)\,ds$.
The two outside intervals contribute
\[
-\tfrac12 f(t)(\log(b/t)+\log(b/(b-t))).
\]
Since $1-z^2=4t(b-t)/b^2$, the scalar becomes
$\log(\pi b)+\gamma+\tfrac12\log(1-z^2)$. This identity is used only
almost everywhere. Subtracting the response from the ruling term and
averaging the divided difference with its transpose gives the coefficient
$1/4$ in the energy. The uniform error costs $b/10^6$ times the square
mass by $2|uv|\le u^2+v^2$. The baseline pays for it. The edge charge
agrees with the two closed edge integrals up to their null endpoints.

## From a finite mesh to a real gap

Let $p(s)$ be the binomial minorant in normalized distance and $B$ its
odd primitive with $B(0)=0$. The physical minorant is $p(x/b)/b$.
The half-row at $|z|=v$ is
$[B((1+v)/2)+B((1-v)/2)]/2$. Its derivative is nonpositive since
$p$ decreases on $[0,1]$. Apply the decreasing row at each right endpoint,
the increasing polynomial potential at the left endpoint, and the edge
cost at the right endpoint. The resulting rational bound is $643/5000$
after charging $3b/10$. For a row $u$ annihilating the powers $0,\ldots,32$,
the degree-32 convolution vanishes. The constant $7/4$ of the regular model
also vanishes. Its remaining variation is at most $3/10$, so the charge
covers the entire regular term. Rounding down to $1/10$ preserves the
same Schur allowance as the existing certificate.

## Identifying the blocks by exact integration

Work on the interval. A polynomial lift need not extend by zero to a smooth
band. Write $P_i(z)$ for the Legendre polynomials with $P_i(1)=1$ and
$m_i=b/(2i+1)$. The triangular leading coefficients are nonzero.
For $x_i=\langle f,P_i\rangle/m_i$ and $p=\sum x_iP_i$, the difference
$u=f-p$ therefore annihilates every retained ordinary moment. All inner
products below use $dt=D\,dz$.

Let $T P_i$ include the singular response, the multiplication term and
the model convolution. For a monomial $z^j$ the singular contribution is
\[
\frac12\sum_{k=1}^j z^{j-k}\frac{2z^k-1-(-1)^k}{k}.
\]
This follows by splitting the divided difference at $z$. For the degree
$n$ kernel coefficient $c_n$, put $s=z\pm v$ in the normalized integral.
The contribution is
\[
c_nD^{n+1}\sum_{\ell=0}^j {j\choose\ell} z^{j-\ell}
\frac{(1-z)^{n+\ell+1}+(-1)^\ell(1+z)^{n+\ell+1}}{n+\ell+1}.
\]
The two terms retain exactly the powers of parity $\ell$. In particular
$TP_i$ has parity $i$. Write $TP_i=R_i-\lambda\chi P_i$ with
$\chi=\mathbf1_{|z|>49/50}$ and $\lambda=491/1000$.
For a power $z^k$, the edge integral is
$D(1+(-1)^k)(1-(49/50)^{k+1})/(k+1)$. The full interval uses the
same formula with edge threshold zero.

Form $A_{ij}=\langle P_i,TP_j\rangle$ and let $\Pi$ denote orthogonal
projection onto the retained polynomials. The adjusted matrix is
\[
S_{ij}=A_{ij}-10\left(\langle TP_i,TP_j\rangle
             -\sum_{k=0}^{32} A_{ki}A_{kj}/m_k\right).
\]
Indeed, the expression in parentheses is the Gram of $(1-\Pi)TP_i$.
In particular the singular response disappears from the residual.
Expanding the symmetric energy and using Fubini for the bounded divided
differences gives $Q(f)=x^TAx+2\langle u,(1-\Pi)Tp\rangle+Q(u)$.
The high gap and completion of the square give $Q(f)\ge x^TSx$.
All mixed-parity entries vanish, including the projection subtraction.

The [independent replay](../benchmarks/first-return-identification.py)
computes this formula using Rodrigues coefficients, exact monomial
integrals and subtraction of the projected Gram. The
[original generator](../benchmarks/first-return-rational.py) uses the
three-term recurrence, an explicit harmonic diagonal and residual
polynomials on three cells. The independent replay reads the actual Lean
centres and radii. Symmetry reduces the 545 same-parity entries to
289 upper-triangular checks. Reflection accounts for 544 ordered
mixed-parity entries. The two diagonal mutations move a centre by three
units of the last dyadic place and must fail.

The independent computation checks the submitted arithmetic and the
negative controls. The following proof also derives the entries from real
integrals inside Lean.

## What the kernel checks

| Result | Scope |
| --- | --- |
| [comparison_le_defect](../ArakelovHodge/FirstReturnDefect.lean) | Every smooth band row supported on the physical strip at the origin |
| [high_gap](../ArakelovHodge/FirstReturnGap.lean) | Every continuous row Lipschitz on the strip and annihilating powers 0 through 32 |
| [high_strip_sign](../ArakelovHodge/FirstReturnDefect.lean) | All translates and widths through 7/10 for those vanishing moments, including [the four controls](../test/FullStripCertificate.lean) |
| [projected_form](../ArakelovHodge/FirstReturnProjection.lean) | The joint allowance and parity decomposition for integrable column products with the specified reflection and symmetry laws |
| [Even.exact_psd](../ArakelovHodge/FirstReturnExactEven.lean) and [Odd.exact_psd](../ArakelovHodge/FirstReturnExactOdd.lean) | The exact rational entries cast to real matrices, checked against the original boxes |
| [cells_integral](../ArakelovHodge/FirstReturnCells.lean) and [exact_enclosures](../ArakelovHodge/FirstReturnTransfer.lean) | Three open-cell polynomial identities per density plus a rational integral equality imply the two analytic enclosures |
| [projected_defect](../ArakelovHodge/FirstReturnTransfer.lean) | The sign given the projected expansion and column evidence |

## Specializing the proof to arbitrary rows

[The recurrence](../ArakelovHodge/N6Legendre.lean) identifies the integer
rows divided by their common denominator with $P_n(2t/b-1)$ for
$0\le n\le32$. [Coverage](../ArakelovHodge/N6Span.lean) uses the nonzero
leading coefficients and solves the ordinary moment Gram system.
For every smooth row $f$ this produces a lift $v=\sum_i x_i p_i$ for which
$u=f-v$ annihilates powers 0 through 32. Only $u$ enters the high-space
estimate.

[The operator](../ArakelovHodge/N6Operator.lean) integrates the divided
difference and the regular kernel, then adds the potential. A Lipschitz
bound controls the diagonal singularity. Swapping the two integration
variables proves symmetry and identifies the diagonal with the comparison.
[Monomial integration](../ArakelovHodge/N6Formula.lean) splits each absolute
power at the evaluation point. [The response](../ArakelovHodge/N6Response.lean)
applies that formula in the physical coordinate and subtracts the edge
charge. [All 33 image identities](../ArakelovHodge/N6Images.lean) are
checked by kernel reduction.

Write $q_i=T p_i$ and $r_i=q_i-d_i$ for the submitted polynomial $d_i$.
[The expansion](../ArakelovHodge/N6Expansion.lean) is
\[
 C(f)=\langle v,\sum_i x_i q_i\rangle+
 2\langle u,\sum_i x_i r_i\rangle+C(u).
\]
Only the degree bound on $d_i$ is needed to drop its pairing with $u$.
The proof avoids any assumption that the submitted projection is optimal.

[Cell witnesses](../ArakelovHodge/N6Witness.lean) supply the edge, middle
and edge polynomial identities for $p_i q_j-10r_i r_j$. The integral
equality follows by evaluating physical monomial moments with a common
integer denominator. [The checks](../ArakelovHodge/N6Check.lean) cover
every ordered same-parity entry, including both orientations.
[The two enclosures](../ArakelovHodge/N6Blocks.lean) and reflection give
the joint bound for arbitrary coefficients.

[Table.strip_sign and Table.four_signs](../ArakelovHodge/N6Signs.lean)
combine the bound with the high-space gap and the true defect comparison.
For each translate the four widths are $69/100$, $693/1000$, $694/1000$
and $7/10$. The conclusion is nonnegativity for all supported band rows.
Larger widths and the global weak Hodge inequality remain open here.
Neither RH nor Weil positivity enters the argument.
