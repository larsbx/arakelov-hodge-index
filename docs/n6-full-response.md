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
the joint allowance subtracted is positive semidefinite. At the benchmark
widths, numerical results on two columns are available. Certified
enclosures over the spanning lift family, and accepted full matrix
certificates on both sides of $\log 2$, are still required.

A single certified matrix at the origin for the widest proposed strip
would suffice. Translation leaves the defect unchanged, and restriction
to a narrower strip preserves nonnegativity. In particular, the width
$7/10$ would cover the three narrower benchmark widths and every translate.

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
checks both boxes via the Lean kernel. The connection of these boxes to
the analytic comparison and the lower comparison to the strip defect
are proof obligations in Lean. The four strip signs depend on those steps.
