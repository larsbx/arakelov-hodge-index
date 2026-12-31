# N6 · Translation graphs on the log plane

[TranslationComparison.lean](../ArakelovHodge/TranslationComparison.lean)
constructs a single surface with a graph assignment for all tests.
The statement of **Plane.surface_witness** is

~~~lean
∃ S : Surface, ∃ G : Graphs S,
  Descends G ∧ CutoffComparison G ∧ Intersections G
~~~

The carrier, pairing, restriction maps and comparison have no sign
hypothesis. This is a real analytic model of translation correspondences
with boundary rulings. It does not identify the resulting classes with
cycles of the arithmetic-site square. The missing index inequality is
given below.

## The carrier and the two rulings

The plane has coordinates $(s,t)$ in logarithmic scale. The graph of
translation by $x$ has equation $t-s=x$. A band $F$ assigns a real
half-density coefficient to each graph. Its kernel is invariant under
simultaneous translation, so $F(s,t)=f(t-s)$ with $f=F(0,-)$ compactly
supported and $C^1$. Compactness is transverse to the graphs. See
[TranslationPlane.lean](../ArakelovHodge/TranslationPlane.lean).

A class $X=(F,d,e)$ has two **total** degrees. A pure band carries

$$
d_F=\int f(x)e^{x/2}\,dx,\qquad e_F=\int f(x)e^{-x/2}\,dx.
$$

The remaining degrees come from the two boundary rulings. For
$Y=(G,d',e')$ the pairing is

$$
X\cdot Y=I(F,G)+de'+ed'-d_Fe_G-e_Fd_G.
$$

Consequently pure bands pair by $I$ even when the moments are nonzero.
The rulings $(0,0,1)$ and $(0,1,0)$ have square zero and mutual
intersection one. Intersecting with them reads $d$ and $e$.
[TranslationSurface.lean](../ArakelovHodge/TranslationSurface.lean)
uses the computed integral identity and the established analytic
linearity and reflection laws of $K$ to verify bilinearity and symmetry.
The formula defining $I$ uses neither $K$ nor $B$.

**Continuous inputs.** The interface also requires the degree laws for
all continuous compactly supported weights $u$. The graph assignment
records $\int u(x)e^x\,dx$ and $\int u(x)\,dx$ directly. Its interior
band is obtained from $e^{x/2}u(x)$ by a linear retraction onto the band
rows. Algebraic choice supplies such a retraction. No continuity of the
retraction is claimed. The surface laws are proved for every choice.
For a compact $C^1$ row the retraction returns the original band,
including for every test and mixed product. For rough inputs only the
degree and linearity statements are intrinsic to this construction.

## How restriction works

Fix a prime $p$ and write $L=\log p$. The orbit is
$\mathbb R/L\mathbb Z$. Each lift $a$ of a source point gives a
horizontal fibre. At displacement $x$ the two orientations restrict to

$$
R_{p,a,x}(F)=F(a,a+x)[a+x]+F(a,a-x)[a-x].
$$

The brackets denote point divisors on the circle. This linear map
ignores the boundary coordinates. Changing the lift of $a$ leaves the
divisor unchanged. For $x>0$ the first endpoint returns to $[a]$ exactly
when $x=jL$ for an integer $j\ge1$. Both endpoints then coincide, and
the weights add. They need not be equal.

At $x=\log(m/n)$ the degree is $f(x)+f(-x)$, exactly the normalized
order of the [#12 chart](n6-germ.md). Thus restriction gives the
required family of labelled orbit divisors. Passing to the quotient by
periodic principal changes defines the diagonal evaluation. Lean proves
independence of the prime and fibre used to read the family. That step
uses **all** rational labels on the chosen orbit. It does not replace
the sum over primes by a single prime. See
[OrbitRestriction.lean](../ArakelovHodge/OrbitRestriction.lean).

## The intersection calculation

Two kernels with sources $s$ and $s+x$ meet over a common target $t$.
Their overlap is

$$
H_s(x)=\int_{\mathbb R} F(s,t)G(s+x,t)\,dt.
$$

Changing variables to $t-s$ shows that $H_s(x)=(f*\check g)(x)$
independently of $s$. The composed band has entries $H_s(u-s)$ at
$(s,u)$. Restricting it gives the two weighted endpoints before taking
degree. The inverse in the second factor agrees with the twisted
transpose after centring.

**Finite places.** The starting formula in
[Incidence.lean](../ArakelovHodge/Incidence.lean) integrates over two
fundamental domains, with independent origins $a,b$. For a deck shift $x$
the mass is

$$
M_p(x)=\int_a^{a+L}\sum_{k\in L\mathbb Z}
   \int_b^{b+L} F(s,s+k+z)G(s+x,s+k+z)\,dz\,ds .
$$

The same target lift occurs in both factors. Compact support leaves
only finitely many target sheets. Unfolding the target domain gives
$H_s(x)$ and the source integration contributes $L$. The pair of inverse
shifts therefore has mass $L\deg R_{p,a,x}(F\circ G^\top)$. Summing
the nonzero pairs with the half-density $e^{-jL/2}$ produces the
prime term. The sums over sheets, iterates and primes are summable.

**Real place.** The two normal maps $y\mapsto y-(\pm e^x)y$ give
inverse absolute derivatives $|1\mp e^x|^{-1}$. Their mean, multiplied
by $e^{x/2}$, weights $H_s(x)+H_s(-x)$ for $x>\log(1+t)$.
At the identity use $H_s(0)$ and the finite part from #12,
$\log(t/(2+t))$ plus the Gamma calibration. The period weights,
normalization and local intersection prescription are model inputs.
Their origin in a global arithmetic intersection theory remains to be proved.

**Comparison.** At each positive cutoff the resulting sum equals the
trace of the restricted composition. Taking the limit yields
$I(F,G)=\delta(F\circ G^\top)$. For the exact tests this is
$B(f,g)$. The proof of **Plane.compare_graphs** goes through the
fundamental-domain calculation before taking the limit. No surface
comparison hypothesis is required.

## What remains

**Plane.index_iff** reduces weak Hodge for the full carrier to the
following inequality for every band, including those with nonzero moments.

$$
I(F,F)\le 2d_Fe_F.
$$

This follows as an equivalence by setting both total degrees to zero.
The [ruling section calculation](n6-sections.md) gives the restriction
estimate on the full plane and proves the inequality on subspaces with
a gap in their pairwise displacements. It reduces the general case to a
mixed bound across a smooth cut. That bound and the geometric realization
on the arithmetic site remain open. The external RH proof and the
positivity-to-realization constructor are absent from the argument.

## Sources and checks

- [Geometry of the scaling site, v1](https://arxiv.org/pdf/1603.03191v1),
  §5, for the periodic orbits and divisor theory.
- [The Weil proof and the geometry of the adeles class space, v1](https://arxiv.org/pdf/math/0703392v1),
  (6.9) and §7.1, for the transpose and scaling correspondences.
- [Weil positivity and Trace formula, v1](https://arxiv.org/pdf/2006.13771v1),
  (39), (149) and (150), for the local normalizations.
- [Plane controls](../test/Plane.lean) check the exact witnesses, changes
  of fundamental domain, extension and principal representatives, a
  half-period that fails to return and a pair separating opposite lifts.
