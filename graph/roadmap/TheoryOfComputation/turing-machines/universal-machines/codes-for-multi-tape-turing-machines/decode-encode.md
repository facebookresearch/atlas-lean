# Code round-trip

Let $\alpha$ be an encodable type equipped with an encoding function
$\operatorname{encode} \colon \alpha \to \mathbb{N}$ and decoding function
$\operatorname{decode} \colon \mathbb{N} \to \operatorname{Option}(\alpha)$. Then for every
$a \in \alpha$, decoding the natural number $\operatorname{encode}(a)$ recovers $a$:

$$
\operatorname{decode}(\operatorname{encode}(a)) = \operatorname{some}(a).
$$
