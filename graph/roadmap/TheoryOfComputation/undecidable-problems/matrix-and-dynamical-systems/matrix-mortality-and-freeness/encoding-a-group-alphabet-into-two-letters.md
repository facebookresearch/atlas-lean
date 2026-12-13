# Conjugates of one generator freely generate a free subgroup

Sending the $i$-th generator to a word of two letters that records $i$ gives an injective homomorphism of free groups.

**Setting.** A *group alphabet* is a set $\Gamma = \{z_1, \ldots, z_\ell, \overline{z_1}, \ldots, \overline{z_\ell}\}$ in which $\overline{z_i}$ is the formal inverse of $z_i$, and $\Gamma_2 = \{c, d, \overline{c}, \overline{d}\}$ is a *binary group alphabet*, one with two generators. Write $\mathrm{FG}(\Gamma)$ for the free group on $z_1, \ldots, z_\ell$ and $\mathrm{FG}(\Gamma_2)$ for the free group on $c, d$.

**Lemma (Birget and Margolis).** The homomorphism $\alpha : \mathrm{FG}(\Gamma) \to \mathrm{FG}(\Gamma_2)$ determined by

$$\alpha(z_i) = c^i d \overline{c}^{\,i} \quad (1 \le i \le \ell),$$

so that $\alpha(\overline{z_i}) = c^i \overline{d} \, \overline{c}^{\,i}$, is injective. Equivalently, the elements $c^i d \overline{c}^{\,i}$ for $1 \le i \le \ell$ form a free basis of the subgroup of $\mathrm{FG}(\Gamma_2)$ they generate.

## Remarks

The source's claims beyond the statement above. The source states the lemma for the map on letters: "Define the mapping $\alpha : \Gamma \to \mathrm{FG}(\Gamma_2)$ by $\alpha(z_i) = c^i d c^{-i}$, and $\alpha(\overline{z_i}) = c^i \overline{d} c^{-i}$, where $1 \le i \le \ell$. Then $\alpha$ is a monomorphism, that is, an injective morphism. Note that $\alpha$ can be extended to domain $\mathrm{FG}(\Gamma)$ in the usual way." (Lemma 2, page 132:4.) Injectivity of a map defined on letters alone carries no content here; the statement above is the induced homomorphism's injectivity, which is what the source's own citation of Birget and Margolis supplies and what its later use requires.

## Depends on

- [Free group](../../../../GroupTheory/free-groups/free-group.md)

## Proof depends on

- That $\{a^n b a^{-n} : n \ge 0\}$ is a Nielsen basis, which Birget and Margolis record in the proof of their Proposition 1.2 and which gives the injectivity above. No page states it.

## Sources

- S.-K. Ko, R. Niskanen and I. Potapov, "On the identity problem for the special linear group and the Heisenberg group", in *45th International Colloquium on Automata, Languages, and Programming (ICALP 2018)*, LIPIcs 107, paper 132, 2018, doi:[10.4230/LIPIcs.ICALP.2018.132](https://doi.org/10.4230/LIPIcs.ICALP.2018.132): Lemma 2, page 132:4, which states it citing Birget and Margolis. Read in the published version.
- J.-C. Birget and S. Margolis, "Two-letter group codes that preserve aperiodicity of inverse finite automata", *Semigroup Forum* 76:159–168, 2008, doi:[10.1007/s00233-007-9024-6](https://doi.org/10.1007/s00233-007-9024-6); read in arXiv:math/0701264v1 ([arXiv](https://arxiv.org/abs/math/0701264v1)): Definition 1.1, which makes a group code the image of an injective free-group morphism, and the proof of Proposition 1.2 on page 2, which records that "the set $\{a^n b a^{-n} : n \ge 0\}$ is a well-known Nielsen basis". Restricting that basis to the indices $1 \le i \le \ell$ leaves a Nielsen basis of the subgroup it generates, so the map above is injective.
