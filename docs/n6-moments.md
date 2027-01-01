# N6 · How many directions can obstruct weak Hodge?

Fix a width $b>0$ and allow **all** translation bands with row supported
in $[a,a+b]$. There is a finite integer $N$ depending only on the width
such that the [mixed inequality](n6-sections.md#the-remaining-mixed-estimate)
holds for any two such bands whose first $N$ ordinary moments vanish.
Their supports may overlap and may contain prime-power returns.

In fact the unrestricted sign on the strip is equivalent to positive
semidefiniteness of a real symmetric matrix of size $N$. Its entries
are defined by infima. [Strip certificates](n6-certificates.md) prove
positive definiteness for $0<b\le 1/64$. The general signs remain open.
No external RH theorem or Weil positivity assumption enters the reduction.

## The part controlled on every strip

Write $f(t)=F(0,t)$, $H(x)=\int f(t)f(t-x)\,dt$, $M=H(0)$ and
$Q(F)=2d_Fe_F-I(F,F)$. The symmetric pairing $J$ has diagonal $Q$.
The moment vector is

$$
\mu_N(F)_j=\int_{\mathbb R} t^j f(t)\,dt,\qquad 0\le j<N.
$$

These polynomial moments are distinct from the exponential ruling degrees.
For $K$ in the kernel of $\mu_N$, Lean proves $Q(K)\ge M(K)$.
Consequently the numerical section construction works on this entire
subspace with both ruling coordinates free. Applying the discriminant
to $Q(tK+L)$ gives $J(K,L)^2\le Q(K)Q(L)$ for any two kernel elements.

There is no claim of a uniform $N$ as the width grows. The original
`cutFor` uses polynomial approximation. The alternative `explicitCut`
has an [integer size bound](n6-certificates.md#how-many-moments-suffice).

## Why a polynomial helps

For $0<x\le b$, the real-place density satisfies

$$
\lambda(x)=\frac{e^{x/2}}{e^x-e^{-x}}\ \ge\ \frac{1}{2e^b x}.
$$

Put $c=1/(2e^b)$. By Weierstrass approximation, for $0<r\le b$ there
is a polynomial within one of $c/\max(r,|x|)$ throughout $[-b,b]$.
Subtract one to get a polynomial $p$ bounded above at both $x$ and
$-x$ by $\lambda(x)$. Its integral $W$ on $[-b,b]$ is at least
$c\log(b/r)-4b$. We can make $W$ as large as needed by shrinking $r$.
See [PolynomialMinorant.lean](../ArakelovHodge/PolynomialMinorant.lean).

The autocorrelation drops $M-H(\pm x)$ are nonnegative. Thus the
real-place estimate can subtract the integral of

$$
p(x)(M-H(x))+p(-x)(M-H(-x))
$$

over $0<x\le b$ from the previous envelope bound. Folding at zero,
using $H=0$ outside $[-b,b]$, gives the gain
$WM-\int H(x)p(x)\,dx$. This step works for signed $p$.

Choose $W$ at least the [width charge](../ArakelovHodge/BandClusters.lean),
which includes the prime budget, the real-place constant and envelope,
the ruling correction and one extra unit. The result is

$$
Q(F)+P_p(F,F)\ge M(F),\qquad
P_p(F,G)=\iint f(t)g(y)p(t-y)\,dy\,dt.
$$

[Fubini and the polynomial expansion](../ArakelovHodge/BandMoments.lean)
show that $P_p$ depends only on the two moment vectors with
$N=1+\deg p$ (using natural degree). On the zero fibre it vanishes.
On each other fibre it is constant, so $Q$ is bounded below there.
See [MomentIndex.lean](../ArakelovHodge/MomentIndex.lean).

## What the matrix measures

Every moment vector occurs. Multiply a polynomial of degree less than
$N$ by a smooth nonnegative bump inside the strip. If all $N$ moments
vanish, integrating the polynomial squared against the bump gives zero.
The polynomial vanishes on an interval and hence is zero. Equal finite
dimensions now give surjectivity. Prescribing the next moment to be one
produces a nonzero band in the kernel of the first $N$ moments.
See [MomentLift.lean](../ArakelovHodge/MomentLift.lean).

On any linear subspace where $Q\le0$, the moment map is injective.
Indeed, a kernel element there has zero squared mass, hence vanishes.
So every such subspace has dimension at most $N$, including null directions.
This bounds the possible dimension of failure without assigning any sign
to the remaining directions. See [MomentDimension.lean](../ArakelovHodge/MomentDimension.lean).

For fixed strip and cutoff define

$$
q(y)=\inf_{\mu_N(F)=y} Q(F).
$$

[MomentReduction.lean](../ArakelovHodge/MomentReduction.lean) proves
a general result for a real quadratic form with nonempty fibres bounded
below. The infimal function is a quadratic form. For the parallelogram
identity use minimizing sequences in the two fibres, then repeat with
the sum and difference. The identity implies that sums of minimizing
sequences still minimize. Taking limits in the polarized identities
gives real bilinearity. No existence of a minimizing band is needed.

The matrix represents $q$ on the range of the moment map in a chosen
basis. Its dimension is exactly $N$. For any representative $F$,

$$
q(\mu_N(F))\le Q(F).
$$

Hence $Q\ge0$ on the entire strip exactly when this matrix is positive
semidefinite. The centred strips $[-(n+1),n+1]$ exhaust all compact
supports. [MomentMatrix.lean](../ArakelovHodge/MomentMatrix.lean)
proves the equivalences for this countable family, including the one
with existence of a section theory on the full plane.

## How to check a proposed lower bound

For a fixed lift $F$ and $r\ge0$, the following conditions are equivalent.

- $Q(F)-r\le q(\mu_N(F))$.
- $J(K,F)^2\le Q(K)r$ for every $K$ in the moment kernel on this strip.

One direction uses the discriminant on the entire line $F+tK$ inside
the fibre. The other applies the bound to differences of representatives.
In particular, for an arbitrary $F$ and a kernel element $K$,

$$
J(K,F)^2\le Q(K)\bigl(Q(F)-q(\mu_N(F))\bigr).
$$

[MomentResidual.lean](../ArakelovHodge/MomentResidual.lean) also gives
a sufficient certificate. Choose a linear right inverse $L$ of the moment
map and a nonnegative quadratic form $R$ on the moment space. Bound
$J(K,Ly)^2$ by $M(K)R(y)$ for every kernel element, then prove that
the matrix for $Q(Ly)-R(y)$ is positive semidefinite. The mass estimate
makes the certificate sound. Establishing such bounds uniformly is open.

**Why the residual matters.** In the [Lean control](../test/Moments.lean)
the form $(v+2u)^2-u^2$ is positive on each nonzero coordinate axis.
For the projection onto $u$, the lift $(1,0)$ gives three, but the
infimum is minus one at $(1,-2)$. A positive matrix evaluated on selected
representatives alone would miss this failure.
