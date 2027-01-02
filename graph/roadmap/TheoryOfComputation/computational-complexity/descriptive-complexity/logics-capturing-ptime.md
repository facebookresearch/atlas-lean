# Logics capturing PTIME on a class of structures

Vocabularies are finite and relational, and structures are finite. A Boolean query of vocabulary $\tau$ is a class of $\tau$-structures closed under isomorphism. A logic $\mathcal L$ consists of

- (L1) for each vocabulary $\tau$, a decidable set $\mathcal L[\tau]$ of $\mathcal L$-sentences;
- (L2) a binary relation $\models_{\mathcal L}$ between finite structures and $\mathcal L$-sentences such that for each $\tau$ and each $\varphi\in\mathcal L[\tau]$ the class $Q_\varphi$ of all $\tau$-structures $A$ with $A\models_{\mathcal L}\varphi$ is closed under isomorphism.

The query defined by $\varphi$ is $Q_\varphi$, and a Boolean query is definable in $\mathcal L$ when some $\mathcal L$-sentence defines it. The logic $\mathcal L$ captures PTIME if for every vocabulary $\tau$:

- (C1) every Boolean query of vocabulary $\tau$ decidable in polynomial time is definable in $\mathcal L$;
- (C2) there is a computable function that assigns to every $\varphi\in\mathcal L[\tau]$ a polynomial $p$ and an algorithm $M$ such that $M$ decides $Q_\varphi$ in time $p(n)$, where $n$ is the size of the input structure.

Let $\mathcal C$ be a class of structures closed under isomorphism, and write $|A|$ for the number of elements of the universe of $A$. The logic $\mathcal L$ captures PTIME on $\mathcal C$ if for every vocabulary $\tau$:

- (C1)$_{\mathcal C}$ for every Boolean query $Q$ of vocabulary $\tau$ decidable in polynomial time there is $\varphi\in\mathcal L[\tau]$ such that, for every $\tau$-structure $A\in\mathcal C$, $A\models_{\mathcal L}\varphi$ if and only if $A\in Q$;
- (C2)$_{\mathcal C}$ there is a computable function that assigns to every $\varphi\in\mathcal L[\tau]$ a polynomial $p$ and an algorithm $M$ that, given a $\tau$-structure $A\in\mathcal C$, decides whether $A\models_{\mathcal L}\varphi$ in time $p(|A|)$.

In (C1)$_{\mathcal C}$ the sentence only has to agree with $Q$ on members of $\mathcal C$, and in (C2)$_{\mathcal C}$ the algorithm is only required to be correct and fast on members of $\mathcal C$.

## Depends on

- [Logics on finite structures as query languages](finite-model-theory/logics-on-finite-structures-as-query-languages.md)
- [The complexity class P](../../complexity-classes/the-classes-p-np-and-conp/p.md)

## Sources

- M. Grohe, *The Quest for a Logic Capturing PTIME*, *Proceedings of the 23rd Annual IEEE Symposium on Logic in Computer Science (LICS 2008)*, IEEE, 2008, pp. 267–271, author copy <https://www.ai.rwth-aachen.de/global/show_document.asp?id=aaaaaaaaabbtbxq>, the sections on logics capturing PTIME (conditions (L1), (L2), (C1) and (C2)) and on capturing PTIME on classes of structures (conditions (C1)$_{\mathcal C}$ and (C2)$_{\mathcal C}$).
