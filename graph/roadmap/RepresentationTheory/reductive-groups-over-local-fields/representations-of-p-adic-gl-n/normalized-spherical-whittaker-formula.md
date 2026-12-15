# Shintani's formula for a normalized spherical Whittaker function

Let $n\ge 1$ and let $F$ be a non-archimedean local field of characteristic zero, with ring of integers $\mathcal O$, uniformizer $\varpi$ and residue field of order $q$. Put $K=\mathrm{GL}_n(\mathcal O)$. Let $\psi:F\to\mathbb C^\times$ be an additive character trivial on $\mathcal O$ with $\psi(\varpi^{-1})\ne 1$. Let $\pi$ be an irreducible unramified generic representation of $\mathrm{GL}_n(F)$ with [Satake parameters](../representations-of-p-adic-reductive-groups/cartan-decomposition-and-satake-isomorphism.md) $A_\pi=\operatorname{diag}(\mu_1(\varpi),\ldots,\mu_n(\varpi))$. Fix a $K$-fixed function $W^\circ$ in its [Whittaker model](whittaker-models-for-gl-n.md) $\mathcal W(\pi,\psi)$ satisfying $W^\circ(1)=1$.

For $J=(j_1,\ldots,j_n)\in\mathbb Z^n$, put $\varpi^J=\operatorname{diag}(\varpi^{j_1},\ldots,\varpi^{j_n})$. Let $B_n$ be the upper triangular Borel subgroup and $\delta_{B_n}$ its modulus character, given on the diagonal by $\delta_{B_n}(\varpi^J)=q^{-\sum_{i=1}^n(n+1-2i)j_i}$. When $j_1\ge\cdots\ge j_n$, let $\chi_J$ denote the character of the irreducible [algebraic representation](../../lie-and-topological-representations/schur-weyl-duality/algebraic-representation.md) of $\mathrm{GL}_n(\mathbb C)$ indexed by the [dominant weight](../../lie-and-topological-representations/schur-weyl-duality/dominant-integral-weights.md) $J$. Then

$$
W^\circ(\varpi^J)=
\begin{cases}
\delta_{B_n}^{1/2}(\varpi^J)\chi_J(A_\pi),&j_1\ge\cdots\ge j_n,\\
0,&\text{otherwise}.
\end{cases}
$$

## Depends on

- [Whittaker models and the Gelfand–Kazhdan theorems for GLₙ](whittaker-models-for-gl-n.md)
- [Cartan decomposition and Satake isomorphism for special maximal compact subgroups](../representations-of-p-adic-reductive-groups/cartan-decomposition-and-satake-isomorphism.md)
- [Algebraic representations of the general linear group](../../lie-and-topological-representations/schur-weyl-duality/algebraic-representation.md)
- [Determinant twists for dominant integral weights](../../lie-and-topological-representations/schur-weyl-duality/dominant-integral-weights.md)

## Proof depends on

- [Spherical Hecke algebra and convolution structure](../reductive-structure-and-satake-theory/spherical-hecke-algebra-and-convolution.md)
- [Elementary symmetric polynomials](../../../Algebra/polynomials/multivariate-polynomials-and-their-coefficients/symmetric-polynomials/elementary-polynomials.md)

## Expansion

- Prove that the $K$-fixed vectors of $\mathcal W(\pi,\psi)$ form a line (used without proof in Cogdell, *Lectures on L-functions, converse theorems, and functoriality for GL(n)*, Lecture 7, §1).
- Prove that a nonzero $K$-fixed function in $\mathcal W(\pi,\psi)$ does not vanish at the identity (not covered in Cogdell, *Lectures on L-functions, converse theorems, and functoriality for GL(n)*, Lecture 7).
- Prove that $W^\circ(\varpi^J)=0$ unless $j_1\ge\cdots\ge j_n$ (used without proof in Cogdell, *Lectures on L-functions, converse theorems, and functoriality for GL(n)*, Lecture 7, §2).
- For $1\le i\le n$ let $\eta_i=(1,\ldots,1,0,\ldots,0)$ with $i$ ones and let $\Phi_i$ be the characteristic function of $K\varpi^{\eta_i}K$ in the [spherical Hecke algebra](../reductive-structure-and-satake-theory/spherical-hecke-algebra-and-convolution.md) of $(\mathrm{GL}_n(F),K)$. Prove that $\Phi_i$ acts on the $K$-fixed vectors of $\pi$ by the scalar $\Lambda_\pi(\Phi_i)=q^{i(n-i)/2}\sigma_i(\mu_1(\varpi),\ldots,\mu_n(\varpi))$, where $\sigma_i$ is the $i$-th [elementary symmetric polynomial](../../../Algebra/polynomials/multivariate-polynomials-and-their-coefficients/symmetric-polynomials/elementary-polynomials.md) (Cogdell, *Lectures on L-functions, converse theorems, and functoriality for GL(n)*, Lecture 7, §1).
- Put $I_i=\{\epsilon\in\{0,1\}^n:\epsilon_1+\cdots+\epsilon_n=i\}$. Prove that $\Lambda_\pi(\Phi_i)W^\circ(\varpi^J)=q^{i(n-i)/2}\sum_{\epsilon\in I_i}\delta_{B_n}^{-1/2}(\varpi^\epsilon)W^\circ(\varpi^{J+\epsilon})$ for every $J$ with $j_1\ge\cdots\ge j_n$ and every $1\le i\le n$ (Cogdell, *Lectures on L-functions, converse theorems, and functoriality for GL(n)*, Lecture 7, §2, Proposition 7.3).
- Prove that $\chi_{\eta_i}\chi_J=\sum\chi_{J+\epsilon}$ for every $J$ with $j_1\ge\cdots\ge j_n$, the sum running over the $\epsilon\in I_i$ with $j_1+\epsilon_1\ge\cdots\ge j_n+\epsilon_n$ (used without proof in Cogdell, *Lectures on L-functions, converse theorems, and functoriality for GL(n)*, Lecture 7, §2).
- Prove that $\chi_{\eta_i}$ is the character of the $i$-th exterior power of the standard representation of $\mathrm{GL}_n(\mathbb C)$, so that $\chi_{\eta_i}(A_\pi)=\sigma_i(\mu_1(\varpi),\ldots,\mu_n(\varpi))$ (used without proof in Cogdell, *Lectures on L-functions, converse theorems, and functoriality for GL(n)*, Lecture 7, §2).
- Prove that for nonzero constants $c_1,\ldots,c_n$ there is at most one function $f$ on $\mathbb Z^n$, vanishing off $\{j_1\ge\cdots\ge j_n\}$, with $f(0)=1$ and $c_if(J)=\sum_{\epsilon\in I_i}\delta_{B_n}^{-1/2}(\varpi^\epsilon)f(J+\epsilon)$ for every $J$ with $j_1\ge\cdots\ge j_n$ and every $1\le i\le n$ (used without proof in Cogdell, *Lectures on L-functions, converse theorems, and functoriality for GL(n)*, Lecture 7, §2).

## Sources

- J. W. Cogdell, *Lectures on L-functions, converse theorems, and functoriality for GL(n)*, in *Lectures on Automorphic L-functions*, Fields Institute Monographs 20, American Mathematical Society, 2004; [author's version](https://people.math.osu.edu/cogdell.1/fields-www.pdf), Lecture 7, §§1–2, Propositions 7.3 and 7.4.
