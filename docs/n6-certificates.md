# N6 · What can a strip certificate prove?

For a row supported anywhere in an interval of width $1/64$, Lean proves
$Q(F)\ge M(F)/8$. Every [reduced moment matrix](n6-moments.md) on such
a strip is **positive definite**. This includes all signed rows and
all valid choices of the cutoff. No sign hypothesis enters the proof.

For arbitrary bounded strips the cutoff and residual estimates below
apply even across prime returns. The general matrix signs remain open.

## Why the infimum stays positive

Write $H$ for the autocorrelation, $M=H(0)$ and $r=1/64$. Beyond $r$
the real-place integrand equals $-2M/(e^x-e^{-x})$. Dropping this
negative tail would lose the useful part of the estimate.
[StripSign.lean](../ArakelovHodge/StripSign.lean) integrates three upper bounds.

| Range | Upper bound on the integrand | Upper bound on its integral |
| --- | --- | --- |
| $0<x\le r$ | $2M$ | $2rM$ |
| $r<x\le 1$ | $(1-1/x)M$ | $(1-r-6\log 2)M$ |
| $1<x$ | $-2e^{-x}M$ | $-2M/3$ |

The middle estimate follows from $1-e^{-2x}\le 2x$ and
$(1-x)e^x\le 1$. There is no prime return before $\log 2$.
The constant term is at most $(4\log 2+2/3)M$ and the ruling
contribution is at least $-12rM$. Even dropping the improvement
$-rM$ in the middle row leaves $Q\ge(2\log 2-1-14r)M\ge M/8$.

Strict positivity for each representative alone could still leave
zero as the infimum. [StrictStrip.lean](../ArakelovHodge/StrictStrip.lean)
proves for each moment $y_i$ on $I=[a,a+b]$ that

$$
y_i^2\le 8q(y)\int_I t^{2i}\,dt.
$$

Thus $q(y)\le0$ forces every coordinate to vanish. The argument
uses the probe below with $p(t)=s t^i$ for every real $s$.

## How many moments suffice?

[ExplicitCut.lean](../ArakelovHodge/ExplicitCut.lean) sets $c=1/(2e^b)$,
$s_0=1$ and

$$
s_{k+1}(x)=\tfrac12 s_k(x)\big(3-(x s_k(x)/b)^2\big),
\qquad P_k(x)=c s_k(x)/b.
$$

On $0<x\le b$, the normalized value $u=xs_k(x)/b$ stays in $[0,1]$
and grows by a factor of at least $4/3$ until it reaches $1/2$.
Consequently $P_k$ is even, is at most $c/x$ on the positive half,
and satisfies $2P_k(x)\ge c/x$ from $b(3/4)^k$ up to $b$.
Its integral on the symmetric strip is at least $ck\log(4/3)$.
Taking $k=\lceil\mathrm{charge}(b)/(c\log(4/3))\rceil_+$
gives a valid cutoff of size at most $3^k$.

[IntegerCut.lean](../ArakelovHodge/IntegerCut.lean) bounds $k$ using only
an integer $N\ge b>0$. Each returning prime contributes at most
$2\log p\lfloor b/\log p\rfloor\le 2b$. No prime above $3^N$ returns.
The envelope integrates to four. Together these give

$$
k\le 8\cdot 3^N\big(9+2N(3^N+1)+4N3^N\big).
$$

For $N=1,2$ the integer caps on the iteration count are 696 and 8712.
The corresponding size bounds are enormous. Neither the dimension of
an optimal reduction nor the cost of finding a good minorant follows
from this estimate.

## How much can the lift overstate the minimum?

For a representative $F$ with row $f$, take any polynomial $p$ of
degree below the cutoff. Completing a square on $I$ gives

$$
T_p(F)=2\int f p-\int_I p^2\le M(F).
$$

Both $T_p$ and the correction $P(F,F)$ from the cutoff are constant
on the fibre. Thus $q(y)\ge T_p(F)-P(F,F)$. By the exact residual
test, every moment-kernel band $K$ satisfies

$$
J(K,F)^2\le Q(K)\big(Q(F)+P(F,F)-T_p(F)\big).
$$

This bound has no unknown infimum. It can be too large for a sign
proof. Replacing $Q(K)$ here by the smaller $M(K)$ is unjustified.

[ResidualBounds.lean](../ArakelovHodge/ResidualBounds.lean) also proves
a mass estimate **given** a continuous function $g$ representing
$J(K,F)=\int f_K g$ on the kernel. If $|g-p|\le\epsilon$ throughout
$I$, the kernel annihilates $p$ and Cauchy–Schwarz gives
$J(K,F)^2\le M(K)b\epsilon^2$.

## What does the rational check establish?

[ColumnCertificate.lean](../ArakelovHodge/ColumnCertificate.lean) allows
any finite family $L_i$ in the strip whose moments span. Supply the
preceding representation and error proof for each column. For
$F=\sum x_i L_i$, finite Cauchy–Schwarz bounds the squared interaction by
$M(K)\|x\|^2\sum_i b\epsilon_i^2$. It therefore suffices to enclose

$$
D_{ij}=J(L_i,L_j)-\delta_{ij}\sum_k b\epsilon_k^2
$$

in a certified positive semidefinite box. The separate `Cut.certify_box`
accepts a linear right inverse with any proved quadratic mass residual.

[GramBox.lean](../ArakelovHodge/GramBox.lean) checks rational data.
For centre $A$, radii $E$, rectangular factor $B$ and reserve $d$,
set $W=|A-B^TB-\operatorname{diag}d|+E$ entrywise. Require $E\ge0$
and $\sum_j(W_{ij}+W_{ji})\le2d_i$. The inequality
$2|x_ix_j|\le x_i^2+x_j^2$ pays for all errors. Every symmetric
real matrix enclosed by these intervals is then positive semidefinite.
A failed check is inconclusive.

[Controls](../test/StripCertificates.lean) use the centre with diagonal
two and off-diagonal one. The factor is the row $(1,1)$ and each
reserve is one. Uniform radius $1/2$ passes at equality. Radius
$51/100$ fails. An exact rank-one case passes with zero reserve.
These are synthetic arithmetic controls. The short-strip result is
analytic. A wider strip still needs verified lift data, representing
functions with small errors, and rigorous entry enclosures or another
proof of the sign. No conclusion for the entire exhaustion follows.
