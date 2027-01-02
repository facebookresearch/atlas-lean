# Density is undecidable for nondeterministic one-counter languages

It is undecidable whether every word over the alphabet is an infix of a word accepted by a given nondeterministic one-way one-counter machine with no bound on counter reversals.

**Theorem.** It is undecidable, given a machine accepting a language $L \subseteq \Sigma^*$ in $\mathrm{NCA}$, whether $L$ is [infix-dense](prefix-suffix-and-infix-dense-languages.md), that is, whether $\mathrm{inf}(L) = \Sigma^*$.

## Remarks

The source's claims beyond the statement above. On the reversal-bounded case it states: "In contrast to the undecidability of marked-infix-density and suffix-density for $\mathrm{DCM}(1,3)$ and $\mathrm{NCM}(1,1)$, for infix-density on reversal-bounded nondeterministic pushdown automata, it is decidable. The main tool of the proof is the known fact that the language of all words over the pushdown alphabet that can appear on the pushdown in an accepting computation is a regular language" (Section 3, before Proposition 10), and proves "It is decidable, given $L$ accepted by a one-way reversal-bounded $\mathrm{NPDA}$, whether $L$ is infix-dense." (Proposition 10). On the unrestricted counter that the statement above needs, it states: "We are able to extend the undecidability results to infix-density, but only by using one unrestricted counter and with nondeterminism." (Section 3, before Proposition 8).

## Depends on

- [Reversal-bounded counter machines](reversal-bounded-counter-machines.md)
- [Prefix-dense, suffix-dense and infix-dense languages](prefix-suffix-and-infix-dense-languages.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The halting problem for single-tape machines is undecidable](../../../computability/undecidable-properties-of-programs/halting-problem-for-single-tape-turing-machines/exists-not-tm2-decidable-tm0-halts-on.md)

## Proof outline

Fix a deterministic Turing machine $Z$ accepting a unary recursively enumerable but not recursive set, and an input $a^d$. Let $T$ be the regular set of words encoding computations of $Z$ on $a^d$ from the initial to the halting configuration, and let $L_{na} \subseteq T$ consist of those in which some configuration is not a valid successor of its predecessor; then $T \subseteq L_{na}$ if and only if $Z$ does not halt on $a^d$, and membership in $L_{na}$ is checked by a one-counter machine. Put

$$L' = \overline{\Sigma^* T \Sigma^*}\,\big(L_{na}\, \overline{\Sigma^* T \Sigma^*}\big)^*,$$

which lies in $\mathrm{NCA}$, since an unrestricted counter checks membership in $L_{na}$ for each block. Every word of $\Sigma^*$ factors into blocks from $T$ separated by words with no infix in $T$, so if $T \subseteq L_{na}$ every word is already in $L'$. Conversely, since initial and final states occur only at the ends of words of $T$, a word of $T$ occurring as an infix of a word of $L'$ cannot lie inside one of the blocks without an infix in $T$ and cannot overlap two blocks, so it is one of the $L_{na}$ blocks. Hence $\mathrm{inf}(L') = \Sigma^*$ if and only if $T \subseteq L_{na}$, that is, if and only if $Z$ does not halt on $a^d$.

## Sources

- J. Eremondi, O. H. Ibarra and I. McQuillan, "On the Density of Context-Free and Counter Languages", *International Journal of Foundations of Computer Science* 29(2):233–250, 2018, doi:[10.1142/S0129054118400051](https://doi.org/10.1142/S0129054118400051); numbering of arXiv:1903.03001v1: Proposition 8 (infix-density of $\mathrm{NCA}$ languages) in Section 3 with its proof, and Proposition 10 (decidability of infix-density for reversal-bounded $\mathrm{NPDA}$ languages) in the same section.
