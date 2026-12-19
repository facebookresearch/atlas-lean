# Conditional expectation of a difference

Let $\mu$ be a measure on a set $\Omega$ with a σ-algebra $m_0$, let $m$ be a second σ-algebra on $\Omega$, let $E$ be a real Banach space (a complete real normed vector space), and let $f, g \colon \Omega \to E$ be $\mu$-integrable. Then, $\mu$-almost everywhere,

$$\mu[f - g \mid m] = \mu[f \mid m] - \mu[g \mid m].$$

Here $\mu[h \mid m]$ follows Mathlib's convention: it is the [conditional expectation](conditional-expectation.md) of $h$ given $m$ when $m \subseteq m_0$, the restriction of $\mu$ to $m$ is σ-finite and $h$ is integrable, and it is $0$ otherwise.
