# Closed cyclic two-forms as one-forms modulo exact forms

Let $k$ be a field of characteristic zero and $W$ a finite-dimensional $\mathbb Z$-graded $k$-vector space. Choose a homogeneous basis $x_1,\ldots,x_N$ of the graded dual of $W$. Let $Q$ be a continuous internal-degree-one derivation of the formal function algebra $k\langle\!\langle x_1,\ldots,x_N\rangle\!\rangle$, with product rule $Q(ab)=Q(a)b+(-1)^{|a|}aQ(b)$ for $a$ homogeneous of internal degree $|a|$. Assume $Q^2=0$ and that $Q$ preserves the ideal of series with zero constant term. Let $L_Q$ on cyclic forms be induced by the continuous derivation of bidegree $(1,0)$ sending $x_i$ to $Q(x_i)$ and $dx_i$ to $d(Q(x_i))$ for $1\le i\le N$, with the product rule signed by internal degree. Set $\Omega^{2,\mathrm{cl}}_{\mathrm{cyc}}(W)=\ker(d:\Omega^2_{\mathrm{cyc}}(W)\to\Omega^3_{\mathrm{cyc}}(W))$. Taking the de Rham differential of a representative gives an isomorphism of cochain complexes

$$
d:\bigl(\Omega^1_{\mathrm{cyc}}(W)/d\Omega^0_{\mathrm{cyc}}(W),L_Q\bigr)\xrightarrow{\;\sim\;}\bigl(\Omega^{2,\mathrm{cl}}_{\mathrm{cyc}}(W),L_Q\bigr).
$$

The cochain grading is internal degree: for each $n\in\mathbb Z$, the degree-$n$ terms are $\Omega^{1,n}_{\mathrm{cyc}}(W)/d\Omega^{0,n}_{\mathrm{cyc}}(W)$ and $\Omega^{2,\mathrm{cl}}_{\mathrm{cyc}}(W)\cap\Omega^{2,n}_{\mathrm{cyc}}(W)$, respectively.

## Depends on

- [The completed cyclic de Rham complex](formal-cyclic-de-rham-complex.md)

## Proof depends on

- [Poincaré lemma for positive-degree cyclic forms](formal-cyclic-poincare-lemma.md)

## Sources

- C.-H. Cho and S. Lee, “Notes on Kontsevich–Soibelman's theorem about cyclic $A_\infty$-algebras,” Int. Math. Res. Not. IMRN (2011), no. 22, 5132–5166, doi:10.1093/imrn/rnq191, arXiv:1002.3653v2, §5, first displayed isomorphism in the proof sketch.
