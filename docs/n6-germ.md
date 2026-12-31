# N6 · What does the deformed identity determine?

**Result.** In a real cycle model built from Connes–Consani binomials,
a normalized slope jump reads the contact at each rational scale.
The contact data determine a continuous folded profile. With the real
fixed-point densities, the prime periods and a Gamma normalization, its
trace on every mixed pair is exactly the [#11](https://github.com/larsbx/arakelov-hodge-index/pull/11)
regularized evaluation. Lean proves descent under two explicit relations.

**Limit.** The tangential germ alone leaves a finite contact undetermined.
Even after imposing both descent relations, different choices give
different answers on actual mixed tests. The [log-plane model](n6-plane.md)
supplies restriction maps and a comparison with a specified calibration.
The [N6 program](n6.md) still needs an independent index argument.

## The binomial

In Connes–Consani, [Geometry of the arithmetic site, v1](https://arxiv.org/pdf/1502.05580v1),
Definition 7.6, Theorem 7.7 and (56), let $\alpha=e^x$ be the rational
product of two irrational scales. Combine the left action on $q^n$ and
the right action on $q^m$ by tropical addition. In exponents with
$0<q<1$ this gives the local equation

$$
F(t)=\min\{(1+t)\alpha n,m\},\qquad n,m>0.
$$

The two-sided germ matters. For instance the equations for $(1,1)$
and $(1,2)$ at scale one agree at zero. Only the first bends there.
[The Lean calculation](../ArakelovHodge/TropicalGerm.lean) takes the
left slope minus the right slope, using the minimum convention,

$$
\operatorname{ord} F =
\lim_{t\downarrow0}\frac{2F(0)-F(-t)-F(t)}{t}
=\begin{cases}m&\alpha n=m,\\0&\alpha n\ne m.\end{cases}
$$

Away from a tie a single affine function wins near zero. At a tie
the numerator is exactly $mt$. We divide by $m$ so replacing the two
integers by a common multiple has no effect. Multiplying a tropical
equation by a monomial adds an affine exponent and leaves the jump
unchanged. Using this normalized jump as a real intersection multiplicity
is a modeling choice. The composition theorem supplies the actions.

## Which equivalences are proved?

**Local equations.** For a centred compact $C^1$ coefficient $h$, let
$H(x)=h(x)+h(-x)$. At each $x=\log(m/n)$ take the real weighted chart
$H(x)F/m$. Real weights are applied to the exponents after tropical
addition. Folding corresponds to pairing the two orientations with
their half densities removed. [GermDescent](../ArakelovHodge/GermDescent.lean)
uses local equations modulo affine germs at every such crossing.
Taking orders recovers $H(x)$. Density and continuity give equality
of $H$ everywhere. Conversely equal folded profiles give identical
charts. Thus reflection descends and the quotient remembers exactly the
folded profile. This is an equivalence for the diagonal calculation.
It need not preserve the two separate ruling degrees of graph classes.

**Principal changes on a periodic orbit.** Fix a prime $p$. On the
log circle of period $\log p$, use real-weighted finite divisors. For a
periodic piecewise-linear function in the multiplicative coordinate, put
$x_N=p x_0$, $v_N=v_0$ and $s_0=p s_N$, where $s_i$ is the incoming
slope. At vertex $i$ the outgoing slope is $s_{i+1}$. Then

$$
x_i(s_{i+1}-s_i)
=(x_{i+1}s_{i+1}-v_{i+1})-(x_i s_i-v_i).
$$

The boundary terms cancel. [OrbitDescent](../ArakelovHodge/OrbitDescent.lean)
proves that degree factors through the quotient by the real span of
these principal divisors. This adapts [Geometry of the scaling site,
v1](https://arxiv.org/pdf/1603.03191v1), Proposition 5.4. Arbitrary
real slopes enlarge the model. It does not retain the integral torsion
in Theorem 5.6.

A representative assigns an orbit divisor to each pair $(n,m)$ with
degree equal to the corresponding chart order. Representatives agree
if those labelled divisors agree modulo principal changes. Equality
of the degrees recovers equality of the folded profiles. The function
`Orbit.diagonal` is defined on that quotient. Placing each contact at
one point exhibits representatives for all coefficients. Such a placement
by itself gives no geometric restriction map from a surface. One orbit
is used to test descent of the labelled data, independently of the sum
over all primes in the trace.

## From the contacts to a scalar

[RealCalibration](../ArakelovHodge/RealCalibration.lean) and
[GermTrace](../ArakelovHodge/GermTrace.lean) separate three extra inputs.
The local distributions follow [Weil positivity and Trace formula,
v1](https://arxiv.org/pdf/2006.13771v1), (39) and Appendix B (149)–(150).

1. Average the two real inverse fixed-point determinants and insert
   the half density. For $x>0$ this gives
   $J(x)=\tfrac12 e^{x/2}(|1-e^x|^{-1}+|1+e^x|^{-1})
   =e^{x/2}/(e^x-e^{-x})$.
2. At $m=p^j$, $n=1$, take the period $\log p$ and the half-density
   $p^{-j/2}$ times the chart order. At the identity use $c=H(0)/2$
   because reflection fixes zero.
3. Fix the finite contact by the real Gamma factor
   $G(s)=\pi^{-s/2}\Gamma(s/2)$. Lean computes
   $\kappa_0=-2G'(1)/G(1)=\log(4\pi)+\gamma$.
   Choosing the logarithmic derivative is separate from evaluating it.

For positive germ parameter $t$, use the displacement $s=\log(1+t)$
of the left action as the cutoff. The actual choice to truncate at this
displacement is explicit. The primitive from #11 becomes
$\log(t/(2+t))$. The trace before taking the limit is

$$
\kappa c + \int_{\log(1+t)}^\infty H(x)J(x)\,dx
+ c\log\frac{t}{2+t}
+\sum_p\log p\sum_{j\ge1}p^{-j/2}H(j\log p).
$$

The definition uses the quotient profile. Its values at rational crossings
are the normalized orders, and `profile_unique` proves that no other
continuous extension fits them. The limit is $K(h)+(\kappa-\kappa_0)h(0)$.
For $h=f*\check g$ the identity and return terms agree with the tagged
branch from #11. At $\kappa_0$ the result is $B(f,g)$.

## Why both qualifications matter

[GermObstructions](../ArakelovHodge/GermObstructions.lean) supplies two
tests of the construction.

- Holding the local equations fixed, every $\kappa$ gives a convergent
  trace on the quotient. One admissible mixed pair has $h(0)>0$ and
  distinguishes every pair of choices. Descent and convergence alone
  cannot fix the scalar.
- On the larger coefficient domain, square a small translated
  correlation centred at $(\log 2)/2$. The result vanishes at zero and
  at every oriented return but has strictly positive real integral.
  Retaining only those samples would lose this distinction from zero.
  The square is a compact $C^1$ coefficient. No assertion that it is
  itself a mixed pair is needed.

For a proposed surface, `Orbit.surface_descent` needs geometric
restriction to the labelled orbit classes compatible with class equality.
`Germ.intersections` separately needs an independent calculation of the
pairing against the calibrated trace. By `trace_mixed` that comparison
is as strong as the required kernel identity. On the log plane,
`Plane.restriction_map` identifies the pullback before passage to
classes. `Plane.compare_graphs` computes the pairing on all pure bands
by unfolding the target integral. Both proofs are independent of positivity.

## External RH proof

Levent Alpöge's [20 November 2026 announcement](https://alpo.ge/remark.pdf)
and Andrew Sutherland's [independent verification record](https://math.mit.edu/~drew/grh/)
cover the external Lean proof with Claude. See also the
[shorter proof at 72fead1](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207).
This repository does not import or rebuild those developments. Combining an
external RH proof with N4 would give abstract existence. It would leave
the local geometric construction and its independence question unchanged.
