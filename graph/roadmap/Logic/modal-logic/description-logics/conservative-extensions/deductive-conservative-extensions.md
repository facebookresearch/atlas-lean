# Deductive conservative extensions in ALCQIO

Let $\mathcal T_1$ and $\mathcal T_2$ be [ALCQIO TBoxes](alcqio-tboxes.md) and let $\Gamma \subseteq \mathrm{sig}(\mathcal T_1)$ be a signature. The union $\mathcal T_1 \cup \mathcal T_2$ is a *$\Gamma$-conservative extension* of $\mathcal T_1$ if for every $C,D \in \mathrm{ALCQIO}(\Gamma)$,

$$
\mathcal T_1 \models C \sqsubseteq D
\quad\Longleftrightarrow\quad
\mathcal T_1 \cup \mathcal T_2 \models C \sqsubseteq D.
$$

When $\Gamma = \mathrm{sig}(\mathcal T_1)$, it is called a *conservative extension* without qualification.

## Depends on

- [ALCQIO TBoxes](alcqio-tboxes.md)

## Proof depends on

None.

## Sources

- C. Lutz, D. Walther and F. Wolter, “Conservative Extensions in Expressive Description Logics”, *Proceedings of IJCAI 2007*, pp. 453–458, [proceedings PDF](https://www.ijcai.org/Proceedings/07/Papers/071.pdf). §2, Definition 1 and the convention following it, p. 454.
