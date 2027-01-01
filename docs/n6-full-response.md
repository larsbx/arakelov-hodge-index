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

The logarithmic-energy comparison keeps the singular kernel exactly
where it influences the low moments. Put (I=[a,a+b]),
(z=2(t-a)/b-1), and (b=7/10). Its quadratic form consists of

- the energy (rac14iint_{I^2}(f(t)-f(s))^2/|t-s|,dt,ds),
- the multiplication potential
  (-1.3655+sum_{j=1}^{12}z^{2j}/(2j)-(491/1000)mathbf 1_{|z|>49/50}),
- the bounded convolution with the degree-ten kernel given in the replay.

The regular kernel being approximated is
(2cosh(x/2)-e^{x/2}/(2sinh x)+1/(2x)), with the cancellation at (x=0)
taken before the Taylor estimate. The Archimedean tail and the exterior
part of the singular energy account for
(-log(pi b)-gamma-rac12log(1-z^2)). A uniform kernel error of
(10^{-6}) costs at most (b,10^{-6}) times the square mass.
The two prime edges at distance (b-log 2) fit inside the rational
edges. The inequality (2uvle u^2+v^2) bounds their contribution by
their square mass times ((log 2)/sqrt2).

The replay uses the first 33 shifted Legendre polynomials as ordinary
moment coordinates. The divided difference of a monomial has a
polynomial integral of the same degree. Symmetry then gives the
logarithmic energy eigenvalues (H_j). The energy has no mixed term
between these moments and their orthogonal complement. For the
complement, a degree-32 polynomial minorant for (1/|t-s|) kills its
convolution contribution. Integrating the minorant and enclosing its row
potential on the rational mesh gives a high-moment lower bound (1/10).
Completing the square subtracts ten times the Gram matrix of the
projected joint response. The replay calculates its entries in
(mathbb Q), using the three cells separated by the rational edges.

The two parity blocks have sizes 17 and 16. The rational replay
constructs Gram boxes with a diagonal reserve of (1/100000).
`FirstReturnArithmetic.lean` checks the boxes via the kernel. The
identification of these boxes with the analytic comparison form and
the transport of that lower comparison to the strip defect are still
proof obligations in Lean. The four strip sign theorems depend on
those steps.
