# Euler product of the equal-rank Rankin–Selberg integral

Use the data of the equal-rank global Rankin–Selberg integral, and suppose $\varphi$, $\varphi'$, and $\Phi=\bigotimes_v\Phi_v$ are pure tensors in the restricted tensor products of their local spaces, with $\varphi$ and $\varphi'$ nonzero. Let $N$ be the subgroup of upper unitriangular matrices in $G=\mathrm{GL}_n$, let $e_n=(0,\ldots,0,1)$ be a row vector, and let $\psi=\prod_v\psi_v$ be a nontrivial continuous unitary additive character of $k\backslash\mathbb A$. On $N(\mathbb A)$ use the character $u\mapsto\psi(\sum_{i=1}^{n-1}u_{i,i+1})$, with the empty sum equal to zero. Write $W_\varphi$ for the global Whittaker function formed using this character and $W_{\varphi'}$ for the one formed using its inverse. At each place $v$, write $\pi_v$ and $\pi'_v$ for the local components of the representations of $\varphi$ and $\varphi'$, respectively. Take $W_v\in\mathcal W(\pi_v,\psi_v)$ and $W'_v\in\mathcal W(\pi'_v,\psi_v^{-1})$, where the indicated characters on $N(k_v)$ are obtained by applying $\psi_v$ or its inverse to the same sum of upper-diagonal entries. Choose these functions so that $W_\varphi=\prod_v W_v$ and $W_{\varphi'}=\prod_v W'_v$ exactly and so that, at almost all finite places, both local functions are right $\mathrm{GL}_n(\mathcal O_v)$-invariant and satisfy $W_v(1)=W'_v(1)=1$. Use a product Haar measure on $G(\mathbb A)$, with $\mathrm{GL}_n(\mathcal O_v)$ of volume one at almost all finite places. Give $N(\mathbb A)$ the product measure in its strictly upper triangular entries induced by an additive Haar measure giving $k\backslash\mathbb A$ volume one and $\mathcal O_v$ volume one at almost all finite places. On each $N(k_v)\backslash G(k_v)$ use the quotient of the corresponding local Haar measures, where $k_v$ is the completion of $k$ at $v$. For $\operatorname{Re}s$ sufficiently large the unfolding is

$$
I(s,\varphi,\varphi',\Phi)=\prod_v\int_{N(k_v)\backslash G(k_v)} W_v(g_v)W'_v(g_v)\Phi_v(e_ng_v)|\det g_v|_v^s\,dg_v,
$$

with the product taken over all places, including the archimedean ones.

## Depends on

- [The equal-rank global Rankin–Selberg integral](rankin-selberg-equal-rank-integral.md)
- [Fourier expansion and global Whittaker models of cusp forms on GLₙ](whittaker-fourier-expansion.md)

## Proof depends on

- [Rapid decay of cusp forms](../automorphic-forms-on-reductive-groups/rapid-decay-of-cusp-forms.md)

## Sources

- J. W. Cogdell, "Lectures on L-functions, converse theorems, and functoriality for GL_n", in Lectures on Automorphic L-functions, Fields Institute Monographs 20, American Mathematical Society (2004), author's version https://people.math.osu.edu/cogdell.1/fields-www.pdf, Lecture 5, pp. 42–43, parabolic sum for E and unfolding immediately after Proposition 5.5.
