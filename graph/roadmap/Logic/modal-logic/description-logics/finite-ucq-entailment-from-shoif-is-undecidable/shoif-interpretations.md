# Interpretations of SHOIF roles and concepts

A *SHOIF interpretation* $\mathcal I = (\Delta^{\mathcal I}, \cdot^{\mathcal I})$ is an [ALC interpretation](../../alc-description-logic/interpretation.md) over the concept names $N_C$, the role names $N_R$ and the individual names $N_I$ of [SHOIF](shoif-concepts.md): a nonempty set $\Delta^{\mathcal I}$, the *domain* of $\mathcal I$, and a mapping $\cdot^{\mathcal I}$ that gives a set $A^{\mathcal I} \subseteq \Delta^{\mathcal I}$ for every concept name $A$, a relation $r^{\mathcal I} \subseteq \Delta^{\mathcal I} \times \Delta^{\mathcal I}$ for every role name $r$, and an element $a^{\mathcal I} \in \Delta^{\mathcal I}$ for every individual name $a$.

The mapping extends to the [SHOIF roles and concepts](shoif-concepts.md) as follows, for every role name $r$, every role $s \in \mathbf R$, all concepts $C$ and $D$ and all individual names $a_1, \dots, a_n$:

- $(r^-)^{\mathcal I} = \{(\delta, \delta') \mid (\delta', \delta) \in r^{\mathcal I}\}$;
- $\top^{\mathcal I} = \Delta^{\mathcal I}$, $\bot^{\mathcal I} = \emptyset$ and $(\neg C)^{\mathcal I} = \Delta^{\mathcal I} \setminus C^{\mathcal I}$;
- $(C \sqcap D)^{\mathcal I} = C^{\mathcal I} \cap D^{\mathcal I}$ and $(C \sqcup D)^{\mathcal I} = C^{\mathcal I} \cup D^{\mathcal I}$;
- $(\forall s.C)^{\mathcal I}$ is the set of $\delta \in \Delta^{\mathcal I}$ such that $\delta' \in C^{\mathcal I}$ for every $\delta'$ with $(\delta, \delta') \in s^{\mathcal I}$;
- $(\exists s.C)^{\mathcal I}$ is the set of $\delta \in \Delta^{\mathcal I}$ such that $(\delta, \delta') \in s^{\mathcal I}$ and $\delta' \in C^{\mathcal I}$ for some $\delta'$;
- $\{a_1, \dots, a_n\}^{\mathcal I} = \{a_1^{\mathcal I}, \dots, a_n^{\mathcal I}\}$.

## Remarks

The source gives the quantifier clauses as "$(\forall r.C)^{\mathcal I} = \{\delta \in \Delta^{\mathcal I} \mid \forall \delta'.(\delta, \delta') \in r^{\mathcal I} \to y \in C^{\mathcal I}\}$" and "$(\exists r.C)^{\mathcal I} = \{\delta \in \Delta^{\mathcal I} \mid \exists \delta'.(\delta, \delta') \in r^{\mathcal I} \wedge y \in C^{\mathcal I}\}$" (p. 249), in which the variable $y$ is bound by no quantifier. The page reads $y$ as the bound element $\delta'$.

## Depends on

- [Interpretation](../../alc-description-logic/interpretation.md)
- [SHOIF roles and concepts](shoif-concepts.md)

## Sources

- S. Rudolph, "Undecidability results for database-inspired reasoning problems in very expressive description logics", in C. Baral, J. P. Delgrande and F. Wolter (eds.), *Proceedings, Fifteenth International Conference on Principles of Knowledge Representation and Reasoning (KR 2016)*, AAAI Press, 2016, pp. 247–256; read in the [proceedings PDF in the AAAI digital library](https://cdn.aaai.org/ocs/12787/12787-57550-1-PB.pdf), whose page numbers are used: the semantics of SHOIF in the section "The Description Logic SHOIF", p. 249.
