# Infinite fans

An *infinite fan* is a [Kripke model for intuitionistic first-order logic](../../kripke-models-for-iqc.md) $(W, \leq, \{\mathcal{A}_w\}_{w \in W})$ such that $W = \{w_0\} \cup V$ is countably infinite, $\leq$ is the reflexive closure of $\{w_0\} \times V$, and the structures $\mathcal{A}_w$, $w \in W$, all have one and the same countably infinite domain $\Delta$.

## Remarks

The source defines: "Call a first-order intuitionistic Kripke model $\big((W, \leq), \Delta, \delta, I\big)$ an *infinite fan* if $W = \{w_0\} \cup V$ is countably infinite and $\leq$ is the reflexive closure of $\{w_0\} \times V$, $\Delta$ is countably infinite and $\delta(w) = \Delta$, for all $w \in W$." (p. 5). Its first-order intuitionistic Kripke model is "a tuple $\mathfrak{M} = (\mathfrak{F}, \Delta, \delta, I)$", where "$\mathfrak{F} = (W, \leq)$ is an intuitionistic Kripke frame—i.e., $\leq$ is a partial order on $W \neq \emptyset$", "$\delta$ is a function associating with every $w \in W$ a set $\delta(w) \subseteq \Delta$, called the *domain* of $w$, in such a way that $\delta(u) \subseteq \delta(v)$ whenever $u \leq v$", "$I$ is a function associating with every $w \in W$ a classical first-order structure $I(w) = (\Delta, P^w, Q^w, \dots)$" and "the truth of predicates is preserved along the accessibility relation $\leq$, that is, for every predicate symbol $P$ and all $u, v \in W$, if $u \leq v$ then $P^u \subseteq P^v$" (pp. 2–3). The page reads such a model with $\delta(w) = \Delta$ for every $w$ as the Kripke model of the linked page whose structure at $w$ has the domain $\Delta$ and the relations $P^w, Q^w, \dots$.

## Depends on

- [Kripke models for intuitionistic first-order logic](../../kripke-models-for-iqc.md)

## Sources

- R. Kontchakov, A. Kurucz and M. Zakharyaschev, "Undecidability of first-order intuitionistic and modal logics with two variables", *Bulletin of Symbolic Logic* 11(3):428–438, 2005, doi:[10.2178/bsl/1122038996](https://doi.org/10.2178/bsl/1122038996); read in the authors' copy at <https://www.dcs.bbk.ac.uk/~roman/papers/expfo.pdf>, whose abstract is the journal's, and cited by its page numbers (1–11), since the journal version could not be opened: Section 2, pp. 2–3 (first-order intuitionistic Kripke models) and p. 5 (infinite fans).
