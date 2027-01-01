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
