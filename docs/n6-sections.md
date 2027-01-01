# N6 · Sections on the translation plane

The [log plane](n6-plane.md) has a section model with an unconditional
restriction bound. For every finite set of displacements, a common
neighbourhood of those displacements supports the full section estimates,
including weak Hodge. The neighbourhood can get very small. **The index
inequality on all bands remains open in this construction.**

## What is a section?

Use $X=e^s$, $Y=e^t$ on the positive plane. For $D=(F,d,e)$ take
polynomials of bidegree bounded by $(d,e)$ with the monomials
$(X-1)^iY^j$ as coordinates. The exponents are nonnegative integers.
A negative bound in either direction leaves the zero space.

Choose a finite list of $m$ real displacements $x_k$ and impose

$$
P(1,e^{x_k})=\exp(f(x_k)+f(-x_k))P(1,e^{-x_k}),
\qquad f(t)=F(0,t).
$$

These equations glue values on the ruling $X=1$. The exponent is the
degree of the two-point restriction from #13. The exponential makes
multipliers compose under addition of classes. This choice of gluing is
part of the model. It is independent of the intersection pairing.
Repeated marks are allowed. A mark at zero with nontrivial multiplier
imposes vanishing at the fixed point.

[RulingSections.lean](../ArakelovHodge/RulingSections.lean) implements
the coefficient spaces directly. The constant column in $X-1$ belongs
to the kernel of the matching matrix. The other columns are free.
Restriction projects onto that kernel and has a right inverse given
by zero higher columns. Dividing a section vanishing along the ruling
by $X-1$ gives an unrestricted polynomial, so identifying the quotient
with a glued section of the smaller degree would require justification.
The proof instead compares dimensions on the two sides.

Write $w(d)=\max(0,\lfloor d\rfloor+1)$ and $h(D)=\dim_\mathbb R H^0(D)$.
For $d\ge0$, rank-nullity gives

$$
h(D)=w(d)w(e)-\operatorname{rank}M(F,e),\qquad
0\le\operatorname{rank}M(F,e)\le m.
$$

For $d\ge1$ the rank term cancels when lowering $d$ by one. For
$0\le d<1$ there is at most one column to lose. Thus $h$ vanishes in
negative total degree, and restriction costs at most $d+e+1$ in
nonnegative total degree. All these results hold on the full plane.

## Where the index inequality enters

Put $Q(F)=2d_Fe_F-I(F,F)$, with $d_F,e_F$ the two exponential
moments. The exact square is $D^2=2de-Q(F)$. The section count proves
$de\le h(D)+h(-D)+m$ for all real degrees, considering the four sign
patterns separately. For the zero canonical class and constant $-2m$
in the numerical section interface, the remaining balance is

$$
2(h(D)+h(-D))-(D^2-2m)
=Q(F)+2(h(D)+h(-D)+m-de).
$$

The second term is nonnegative. The first term is the entire interior
index problem. In fact [Ruling.rr_iff](../ArakelovHodge/StripSections.lean)
proves that the global lower estimate for **any fixed list** is equivalent
to $Q(F)\ge0$ for every band. One direction uses the section count. For
the other, the general index argument applies the estimate to multiples
of $(F,0,0)$. The count stays bounded while the square scales quadratically.

The canonical class and constant here are parameters for a numerical
inequality. This does not construct a dualizing sheaf or compute the
Euler characteristic of the arithmetic-site square. On the subspaces
below the independent analytic estimate gives the sign first. It then
validates the section estimate there. Using this implication backwards
as a proof of the global sign would be circular.

## What can be proved without a sign input?

Let $H(x)=\int f(t)f(t-x)\,dt$ and $M=H(0)$. Then $|H(x)|\le M$
and the moment product is $\int H(x)e^{x/2}\,dx$. This accounts for
signed coefficients without assuming vanishing or equal signs of the
moments.

**Short strips.** If the row is supported in $[a,a+R]$ for a width
satisfying `Narrow`, then $I(F,F)\le-M$ and
$d_Fe_F\ge-6RM$. In particular $Q(F)\ge M/2$ when $24R\le1$.
[BandIndex.lean](../ArakelovHodge/BandIndex.lean) proves that such a
positive width exists. The location $a$ is arbitrary.

**Separated clusters.** Suppose the support has diameter at most $b>0$
and every pairwise distance lies outside $(r,L]$, with $0<r\le L\le1$.
Then $H$ vanishes throughout that annulus. Write

$$
C=\log(4\pi)+\gamma+\int_0^\infty 2e^{-x/2}\,dx,\qquad
P_b=\sum_p W_p(\mathbf 1_{[-b,b]}),
$$

where $W_p$ is the finite-place functional. The indicator is used only
in these finite sums. The [annulus estimate](../ArakelovHodge/ShortSupport.lean)
integrates the missing part of the real-place density. It gives
$W_\infty(H)\le (C-e^{-1}\log(L/r))M$. The prime contribution is
at most $P_bM$ even if the support contains exact returns. The moment
product is at least $-2be^{b/2}M$. Consequently

$$
\log(L/r)\ge e\big(C+P_b+4be^{b/2}+1\big)
\quad\Longrightarrow\quad Q(F)\ge M .
$$

**Arbitrary compact support.** Setting $r=L=1$ in the intermediate
estimate makes the excluded annulus empty. For any width bound $b>0$
we obtain $Q(F)\ge -(C+P_b+4be^{b/2})M$. The theorem `rr_with_remainder`
therefore gives the numerical section inequality for every class with
an additional $(C+P_b+4be^{b/2})M$ on the right. This term grows
quadratically on multiples, exactly the order which prevents passing to
weak Hodge by scaling.

**Finite configurations.** [BandClusters.lean](../ArakelovHodge/BandClusters.lean) chooses a positive
$r$ meeting the logarithmic threshold for each $b,L$. For a finite set $T$, use the least positive distance
between centres, capped at one, divided by three for $L$. Use one plus
the larger of one and the diameter for $b$. The singleton and empty
cases use one as the default distance. The union of the closed intervals
of radius $r/2$ about the centres then meets the support criterion.
The theorem `finite_sections` supplies sections for this whole subspace,
with any finite gluing list and both boundary degrees free.

There is no passage to arbitrary support by taking finer meshes.
The allowed radius depends on the spacing. An interval of length $L$
already contains pairs at the forbidden distance $L$ whenever $r<L$.

## The remaining mixed estimate

[BandGluing.lean](../ArakelovHodge/BandGluing.lean) splits a band by a
smooth transition from $a+R/2$ to $a+R$. Its left part $A$ has width
at most $R$. Its right part $B$ starts at $a+R/2$. At the induction
step the shorter tail already satisfies $Q(B)\ge0$. Define

$$
J(A,B)=d_Ae_B+e_Ad_B-I(A,B).
$$

The missing estimate is $J(A,B)^2\le Q(A)Q(B)$ for these pairs.
If it holds, expanding $Q(A+B)$ proves the next width by induction.
Conversely, applying the global sign to $tA+B$ and taking the
discriminant proves the estimate. This includes null tails. The theorem
`sections_iff_extension` identifies this mixed estimate with existence
of a full-plane section theory satisfying the repository's numerical
interface. Neither direction assumes RH or Weil positivity.

[The moment reduction](n6-moments.md) proves the mixed bound for the
kernel of a finite list of ordinary moments on every bounded strip.
It identifies the remaining signs with positive semidefiniteness of
a countable family of finite matrices defined by fibre infima.

[Controls](../test/Sections.lean) include a band with positive overlap at
each prescribed prime-power shift and two positive moments, as well as
a check that an interval violates the separation hypothesis.
