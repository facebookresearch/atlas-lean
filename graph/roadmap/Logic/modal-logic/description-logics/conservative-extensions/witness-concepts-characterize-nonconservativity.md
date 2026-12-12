# Witness concepts characterize non-conservativity

Let $\mathcal T_1$ and $\mathcal T_2$ be ALCQIO TBoxes and let $\Gamma \subseteq \mathrm{sig}(\mathcal T_1)$. A *witness concept* is a $C \in \mathrm{ALCQIO}(\Gamma)$ that is satisfiable relative to $\mathcal T_1$ but not relative to $\mathcal T_1 \cup \mathcal T_2$. The union is not a [$\Gamma$-conservative extension](deductive-conservative-extensions.md) of $\mathcal T_1$ if and only if there is a witness concept.

## Depends on

- [ALCQIO TBoxes](alcqio-tboxes.md)
- [Deductive conservative extensions in ALCQIO](deductive-conservative-extensions.md)

## Proof depends on

None.

## Sources

- C. Lutz, D. Walther and F. Wolter, “Conservative Extensions in Expressive Description Logics”, *Proceedings of IJCAI 2007*, pp. 453–458, [proceedings PDF](https://www.ijcai.org/Proceedings/07/Papers/071.pdf). §2, the equivalent formulation and definition of witness concept following Definition 1, p. 454.
