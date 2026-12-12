# A group alphabet embeds into a two-letter group alphabet

Sending the i-th generator to a word of two letters that records i gives an injective morphism of free groups.

**Lemma (Birget and Margolis).** Let $\Gamma = \{z_1, \ldots, z_\ell, \overline{z_1}, \ldots, \overline{z_\ell}\}$ be a group alphabet and $\Gamma_2 = \{c, d, \overline c, \overline d\}$ a binary group alphabet. The map $\alpha : \Gamma \to \mathrm{FG}(\Gamma_2)$ with

$$\alpha(z_i) = c^i d \overline{c}^{\,i}, \qquad \alpha(\overline{z_i}) = c^i \overline{d} \, \overline{c}^{\,i} \quad (1 \le i \le \ell)$$

is a monomorphism, that is, an injective morphism, and extends to $\mathrm{FG}(\Gamma)$ in the usual way.

## Depends on

- [Free group](../../../../GroupTheory/free-groups/free-group.md)

## Proof depends on

None.

## Sources

- S.-K. Ko, R. Niskanen and I. Potapov, "On the identity problem for the special linear group and the Heisenberg group", in *45th International Colloquium on Automata, Languages, and Programming (ICALP 2018)*, LIPIcs 107, paper 132, 2018, doi:[10.4230/LIPIcs.ICALP.2018.132](https://doi.org/10.4230/LIPIcs.ICALP.2018.132), whose numbering is used; read in arXiv:1706.04166v5 ([arXiv](https://arxiv.org/abs/1706.04166v5)), which numbers the results differently: Lemma 2, page 132:5, which states it citing J.-C. Birget and S. Margolis, "Two-letter group codes that preserve aperiodicity of inverse finite automata", *Semigroup Forum* 76:159–168, 2008, without proof; that paper was not read here, so the statement is quoted from this citation.
