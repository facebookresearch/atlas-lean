# Temporal interpretations for branching-time ALC

A temporal interpretation is $(\Delta,T,(\mathcal I_w)_{w\in W})$. The time tree $T=(W,E)$ has a nonempty, prefix-closed set $W$ of finite sequences of positive integers, with edges from $w$ to its one-step extensions $wc\in W$. The empty sequence $\varepsilon$ is its root. As in the source, siblings are indexed without gaps, and the edge relation is [serial](../../../temporal-logic/computation-tree-logic/serial.md), so each node has a successor.

Each $\mathcal I_w$ supplies the predicates for concept names and the binary relations for role names of an [ALC interpretation](../../alc-description-logic/interpretation.md); no individual names are needed. Every $\mathcal I_w$ is over the same nonempty domain $\Delta$. Each rigid role $r$ has $r^{\mathcal I_w}=r^{\mathcal I_v}$ for every $w,v\in W$; a local role need not satisfy this condition. KR 2014 does not constrain the concept names across time. In the variant of IJCAI 2015, concept names are also partitioned into countably infinite sets of rigid and local names, and every rigid concept name $A$ must satisfy $A^{\mathcal I_w}=A^{\mathcal I_v}$ for every $w,v\in W$.

## Depends on

- [Concepts of branching-time ALC and EL](ctl-dl-concept.md)
- [ALC interpretation](../../alc-description-logic/interpretation.md)
- [Serial transition systems](../../../temporal-logic/computation-tree-logic/serial.md)

## Sources

- V. Gutiérrez-Basulto, J. C. Jung and T. Schneider, “Lightweight Description Logics and Branching Time: a Troublesome Marriage,” *KR 2014*, AAAI Press, [author copy](https://www.informatik.uni-bremen.de/tdki/research/papers/2014/GJS-KR14.pdf), PDF pp. 2–3 (§2, time trees, ALC interpretations, constant domains and rigid roles).
- V. Gutiérrez-Basulto, J. C. Jung and T. Schneider, “Lightweight Temporal Description Logics with Rigid Roles and Restricted TBoxes,” *IJCAI 2015*, pp. 3015–3021, [proceedings PDF](https://ijcai.org/proceedings/2015/0426.pdf), p. 3016 (§2, rigidity of concept names).
