# Almost everywhere strong measurability of a convolution

Let $\mathbb{K}$ be a nontrivially normed field, such as $\mathbb{R}$ or $\mathbb{C}$, let $E$, $E'$ and $F$ be normed vector spaces over $\mathbb{K}$, where $F$, with the same norm, is also a real normed vector space, and let $L \colon E \times E' \to F$ be a continuous $\mathbb{K}$-bilinear map. Let $G$ be an additive group with a σ-algebra for which the addition $G \times G \to G$, with the product σ-algebra on $G \times G$, and the negation $x \mapsto -x$ are measurable, and let $\mu$ be an s-finite measure on $G$, that is, a countable sum of finite measures (for instance a σ-finite measure), whose image under every right translation $x \mapsto x + c$ is $\mu$. For $f \colon G \to E$ and $g \colon G \to E'$, the convolution $f \star_L g \colon G \to F$ is

$$(f \star_L g)(x) = \int L\big(f(t), g(x - t)\big) \, d\mu(t),$$

a Bochner integral, which is $0$ unless $F$ is complete and $t \mapsto L(f(t), g(x - t))$ is integrable. If $f$ and $g$ are almost everywhere strongly measurable for $\mu$, that is, each equal $\mu$-almost everywhere to a pointwise limit of a sequence of measurable functions with finitely many values, then $f \star_L g$ is almost everywhere strongly measurable for $\mu$.
