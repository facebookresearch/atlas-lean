# Borel regulator map and higher regulators

For a number field $K$ and an integer $n \ge 2$, Borel's regulator is the canonical homomorphism $r_n^{\mathrm{Bo}} \colon K_{2n-1}(\mathcal{O}_K) \to \mathbb{R}(n - 1)^\Sigma_+$ induced by the universal Borel class, defining the higher regulator $R_n(K)$ as the covolume of its image lattice.

**Definition (Borel regulator map and higher regulator).** Let $K$ be a number field with $r_1$ real embeddings and $r_2$ pairs of complex-conjugate embeddings, and let $n \ge 2$ be an integer. Set

$$
d_n := \begin{cases} r_2 & \text{if } n \text{ is even,} \\ r_1 + r_2 & \text{if } n \text{ is odd.} \end{cases}
$$

Let $\Sigma = \operatorname{Hom}(K, \mathbb{C})$ with complex conjugation acting on $\mathbb{C}$ and on $\Sigma$, and denote by

$$
\mathbb{R}(n - 1)^\Sigma_+ := \Bigl(\bigoplus_{\sigma \in \Sigma} (2\pi i)^{n-1}\mathbb{R}\Bigr)^+
$$

the subspace fixed by simultaneous complex conjugation on $\Sigma$ and on $(2\pi i)^{n-1}\mathbb{R}$; its real dimension is $d_n$, with a canonical $\mathbb{Q}$-structure $\mathbb{Q}(n - 1)^\Sigma_+ := (\bigoplus_{\sigma \in \Sigma} (2\pi i)^{n-1}\mathbb{Q})^+$ obtained by dividing every coordinate (both real embeddings and complex conjugate pairs) by $(2\pi i)^{n-1}$. Using the Hurewicz homomorphism $K_{2n-1}(\mathcal{O}_K) \to H_{2n-1}(\mathrm{SL}(\mathcal{O}_K), \mathbb{Z})$ and the universal Borel class $b_n \in H^{2n-1}_{\mathrm{cont}}(\mathrm{SL}(\mathbb{C}), \mathbb{R}(n - 1))$ pulled back along all embeddings $\sigma \in \Sigma$, the **Borel regulator map** is the group homomorphism

$$
r_n^{\mathrm{Bo}} \colon K_{2n-1}(\mathcal{O}_K) \longrightarrow \mathbb{R}(n - 1)^\Sigma_+.
$$

Endow $\mathbb{R}(n - 1)^\Sigma_+$ with the Lebesgue measure $\mu_n$ giving covolume $1$ to the integral lattice $\mathbb{Z}(n - 1)^\Sigma_+ = (\bigoplus_{\sigma \in \Sigma} (2\pi i)^{n-1}\mathbb{Z})^+$ (so the $(2\pi i)^{n-1}$ factor is divided out uniformly on every coordinate). Whenever the image $r_n^{\mathrm{Bo}}(K_{2n-1}(\mathcal{O}_K))$ is a full lattice in $\mathbb{R}(n - 1)^\Sigma_+$ (proved in Borel's theorem), the **$n$-th Borel regulator** $R_n(K) > 0$ is its $\mu_n$-covolume (with $R_n(K) = 1$ when $d_n = 0$).

## Remarks

Burgos Gil (2002) shows that with Borel's standard normalization, $r_n^{\mathrm{Bo}} = 2\,r_n^{\mathrm{Be}}$ on $K_{2n-1}(\mathcal{O}_K)$, so $R_n^{\mathrm{Bo}}(K) = 2^{d_n} R_n^{\mathrm{Be}}(K)$; both normalizations share the same $\mathbb{Q}^\times$-coset.

## Depends on

- [Dirichlet's unit theorem: the logarithmic image of the units is a full lattice](../../../algebraic-number-theory/discriminants-ramification/dirichlet-unit-theorem.md)
- [The ring of integers of a number field is a Dedekind domain](../../../algebraic-number-theory/number-fields-embeddings/ring-of-integers-dedekind.md)

## Proof depends on

- [Dirichlet's unit theorem: the logarithmic image of the units is a full lattice](../../../algebraic-number-theory/discriminants-ramification/dirichlet-unit-theorem.md)
- [The ring of integers of a number field is a Dedekind domain](../../../algebraic-number-theory/number-fields-embeddings/ring-of-integers-dedekind.md)

## Sources

- Armand Borel, *Cohomologie de $\mathrm{SL}_n$ et valeurs de fonctions zêta aux points entiers*, Annali della Scuola Normale Superiore di Pisa, Classe di Scienze (4) 4 (1977), no. 4, 613–636, <http://www.numdam.org/item/ASNSP_1977_4_4_4_613_0/>.
- José Ignacio Burgos Gil, *The Regulators of Beilinson and Borel*, CRM Monograph Series 15, American Mathematical Society, 2002, Chapters 1 and 9, <https://doi.org/10.1090/crmm/015>.
