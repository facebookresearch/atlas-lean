# Taking out what is known

Let $\mu$ be a measure on $(\Omega, \mathcal{F})$, let $\mathcal{G}$ be a second measurable structure on $\Omega$ (in applications a sub-σ-field of $\mathcal{F}$), and let $f, g : \Omega \to \mathbb{R}$ with $f$ strongly measurable for $\mathcal{G}$, $g$ integrable and $f g$ integrable. Then, almost everywhere,

$$
E(f g \mid \mathcal{G}) = f \, E(g \mid \mathcal{G}).
$$

Here $E(h \mid \mathcal{G})$ follows Mathlib's convention: it is the conditional expectation of $h$ given $\mathcal{G}$ when $\mathcal{G} \subseteq \mathcal{F}$, the restriction of $\mu$ to $\mathcal{G}$ is σ-finite and $h$ is integrable, and it is $0$ otherwise. In the usual setting of a probability space and a sub-σ-field, the first two conditions always hold.
