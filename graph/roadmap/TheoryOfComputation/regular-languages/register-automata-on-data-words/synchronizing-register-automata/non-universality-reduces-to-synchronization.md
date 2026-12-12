# Non-universality of register automata reduces to synchronization

Let $\mathcal{R} = \langle L, R, \Sigma, T \rangle$ be a complete [register automaton](synchronizing-data-words.md) over an infinite data domain $D$, equipped with an initial location $\ell_{\mathrm{in}} \in L$ and a set $L_{\mathrm{f}} \subseteq L$ of accepting locations, with [language](language-of-a-register-automaton.md) $L(\mathcal{R})$. Assume that every transition leaving $\ell_{\mathrm{in}}$ has guard $\mathrm{true}$ and updates all registers; the source assumes only that these transitions update all registers, and the page assumes their guards $\mathrm{true}$ as well. Let $\star$ and $\#$ be two letters not in $\Sigma$, and $\mathsf{reset}$ and $\mathsf{synch}$ two locations not in $L$. Let

$$ \mathcal{R}_{\mathsf{syn}} = \langle L \cup \{\mathsf{reset}, \mathsf{synch}\}, R, \Sigma \cup \{\star, \#\}, T_{\mathsf{syn}} \rangle, $$

where $T_{\mathsf{syn}}$ consists of the transitions of $T$ and the following transitions, each with guard $\mathrm{true}$ and updating all registers:

- from $\mathsf{synch}$ to $\mathsf{synch}$ on every letter of $\Sigma \cup \{\star, \#\}$;
- from $\mathsf{reset}$ to $\ell_{\mathrm{in}}$ on $\star$, and from $\mathsf{reset}$ to $\mathsf{reset}$ on every letter of $\Sigma \cup \{\#\}$;
- from every location $\ell \in L$ to $\ell_{\mathrm{in}}$ on $\star$;
- from every location $\ell \in L \setminus L_{\mathrm{f}}$ to $\mathsf{synch}$ on $\#$, and from every location $\ell \in L_{\mathrm{f}}$ to $\mathsf{reset}$ on $\#$.

Then some data word over $\Sigma$ is not in $L(\mathcal{R})$ if and only if $\mathcal{R}_{\mathsf{syn}}$ has a [synchronizing data word](synchronizing-data-words.md). The automaton $\mathcal{R}_{\mathsf{syn}}$ is computed from $\mathcal{R}$, $\ell_{\mathrm{in}}$ and $L_{\mathrm{f}}$, is complete, and has the same registers as $\mathcal{R}$.

## Remarks

The source states: "The non-universality problem is reducible to the synchronization problem for NRAs." (Lemma 8). Its proof, in Section 7, "Proofs for Non-deterministic Register Automata", starts from "an NRA equipped with an initial location $\ell_{\mathrm{in}}$ and a set $L_{\mathrm{f}}$ of accepting locations, where, without loss of generality, we assume that all outgoing transitions from $\ell_{\mathrm{in}}$ update all registers. We also assume that $\mathcal R$ is complete, otherwise, we add some non-accepting location and direct all undefined transitions to it.", constructs $\mathcal{R}_{\mathsf{syn}}$ as above, and says: "We construct an NRA $\mathcal{R}_{\mathsf{syn}}$ such that there exists some data word that is not in $L(\mathcal R)$ if, and only if, $\mathcal{R}_{\mathsf{syn}}$ has some synchronizing data word." It ends: "Note that the reduction preserves the number of registers in the NRAs." Every automaton of the source is complete: "In the rest of the paper, we consider complete RAs" (Section 2).

The source's claims beyond the statement above. "The reduction is based on the construction presented in Theorem 17 in [14]" (Section 7), where [14] is L. Doyen, L. Juhl, K. G. Larsen, N. Markey and M. Shirmohammadi, "Synchronizing words for weighted and timed automata", *FSTTCS 2014*, LIPIcs 29, pp. 121–132.

## Depends on

- [Synchronizing data words of register automata](synchronizing-data-words.md)
- [Language of a register automaton with an initial location](language-of-a-register-automaton.md)

## Proof depends on

None.

## Sources

- K. Quaas and M. Shirmohammadi, "Synchronizing Data Words for Register Automata", *ACM Transactions on Computational Logic* 20(2), 2019, article 11, pp. 1–27, doi:[10.1145/3309760](https://doi.org/10.1145/3309760). Read in arXiv:1710.02329v2 ([arXiv](https://arxiv.org/abs/1710.02329v2)), whose numbering is used here: Section 2 (complete register automata), Section 4 (Lemma 8) and its proof in Section 7, "Proofs for Non-deterministic Register Automata".
