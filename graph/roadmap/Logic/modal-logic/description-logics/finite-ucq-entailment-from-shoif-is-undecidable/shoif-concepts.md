# SHOIF roles and concepts

Let $N_C$, $N_R$ and $N_I$ be countably infinite, pairwise disjoint sets, whose elements are the *concept names*, the *role names* and the *individual names*, and let $N_R$ be partitioned into a set $\mathbf{R_s}$ of *simple* and a set $\mathbf{R_n}$ of *non-simple* role names. The set $\mathbf R$ of *SHOIF roles* consists of the role names $r \in N_R$ and their *inverses* $r^-$, one for each role name. The function $\mathrm{Inv}$ on $\mathbf R$ is given by $\mathrm{Inv}(r) = r^-$ and $\mathrm{Inv}(r^-) = r$ for every $r \in N_R$.

The *SHOIF concepts* form the smallest set that contains every concept name $A \in N_C$ and that contains, for all SHOIF concepts $C$ and $D$, every role $r \in \mathbf R$, every $n \geq 0$ and all individual names $a_1, \dots, a_n$, the concepts

$$
\top, \qquad \bot, \qquad \neg C, \qquad C \sqcap D, \qquad C \sqcup D, \qquad \forall r.C, \qquad \exists r.C, \qquad \{a_1, \dots, a_n\}:
$$

the *top* and *bottom concepts*, *negation*, *intersection* and *union*, *universal* and *existential quantification*, and *nominals*. Here $\top$ stands for $\neg\bot$, $C\sqcap D$ for $\neg(\neg C\sqcup\neg D)$ and $\forall r.C$ for $\neg\exists r.\neg C$, and a nominal $\{a_1,\dots,a_n\}$ is determined by the finite set of its individual names.

## Remarks

The source's claims beyond the statement above. The source lists $\top$, $C\sqcap D$ and $\forall r.C$ among the concept constructors themselves (S. Rudolph, KR 2016, p. 248).

## Sources

- S. Rudolph, "Undecidability results for database-inspired reasoning problems in very expressive description logics", in C. Baral, J. P. Delgrande and F. Wolter (eds.), *Proceedings, Fifteenth International Conference on Principles of Knowledge Representation and Reasoning (KR 2016)*, AAAI Press, 2016, pp. 247–256; read in the [proceedings PDF in the AAAI digital library](https://cdn.aaai.org/ocs/12787/12787-57550-1-PB.pdf), whose page numbers are used: the section *The Description Logic SHOIF* of the preliminaries, p. 248.
