# Independence of the telescopic Bousfield class

For every prime $p$ and height $n \ge 0$, the Bousfield class $\langle v^{-1} F \rangle$ of the telescope of a $v_n$-self-map on a finite $p$-local type-$n$ spectrum $F$ depends only on $p$ and $n$. This defines $\langle T(n) \rangle$ with $\langle K(n) \rangle \le \langle T(n) \rangle$ and a natural map $L_{T(n)} X \to L_{K(n)} X$.

Fix a prime $p$ and height $n \ge 1$ (at $n = 0$, $T(0) = K(0) = H\mathbb{Q}$). Let $F_1, F_2$ be two finite $p$-local spectra of chromatic type $n$, equipped with $v_n$-self-maps $w_1 \colon \Sigma^{d_1} F_1 \to F_1$ and $w_2 \colon \Sigma^{d_2} F_2 \to F_2$.

1. **Independence of self-map:** by asymptotic uniqueness in the periodicity theorem, suitable positive powers of any two $v_n$-self-maps on $F_1$ coincide, so their mapping telescopes are equivalent spectra.
2. **Independence of finite type-$n$ complex:** by the thick subcategory theorem, $F_1$ and $F_2$ generate the same thick subcategory $\mathcal{C}_n$ of finite $p$-local spectra. By asymptotic centrality of $v_n$-self-maps (the periodicity theorem), the collection of finite spectra $Y$ for which $\langle w_1^{-1} F_1 \wedge Y \rangle \le \langle w_2^{-1} F_2 \rangle$ is thick and contains $F_2$; symmetrically, the two telescopes have the exact same acyclic spectra, establishing the equality of Bousfield classes

$$
\langle w_1^{-1} F_1 \rangle = \langle w_2^{-1} F_2 \rangle =: \langle T(n) \rangle.
$$

3. **Comparison with $K(n)$:** since $K(n)_*(v^{-1} F) \cong K(n)_*(F) \neq 0$ and $K(n)_*$ obeys the Künneth isomorphism, every $T(n)$-acyclic spectrum is $K(n)$-acyclic, so $\langle K(n) \rangle \le \langle T(n) \rangle$. Consequently, every $K(n)$-local spectrum is $T(n)$-local, inducing a canonical natural transformation of Bousfield localizations

$$
L_{T(n)} X \longrightarrow L_{K(n)} X
$$

for every spectrum $X$.

## Depends on

- [Mapping telescope of a periodic self-map](telescopic-spectrum.md)
- [Chromatic localization](../chromatic-localization.md)
- [The thick subcategory theorem](../thick-subcategory-theorem.md)
- [The periodicity theorem](../periodicity-theorem.md)

## Proof depends on

- [Mapping telescope of a periodic self-map](telescopic-spectrum.md)
- [The thick subcategory theorem](../thick-subcategory-theorem.md)
- [The periodicity theorem](../periodicity-theorem.md)
- [Chromatic localization](../chromatic-localization.md)

## Sources

- D. C. Ravenel, [*Nilpotence and Periodicity in Stable Homotopy Theory*](https://doi.org/10.1515/9781400882489), Annals of Mathematics Studies **128**, Princeton University Press, 1992, Chapter 7, Section 7.5.
- M. Mahowald and H. Sadofsky, [“$v_n$ telescopes and the Adams spectral sequence”](https://doi.org/10.1215/S0012-7094-95-07812-0), *Duke Mathematical Journal* **78** (1995), 101–129, Section 1.
