# ALCQIO TBoxes

An ALCQIO TBox $\mathcal T$ is a finite set of inclusions $C \sqsubseteq D$ between [ALCQIO concepts](alcqio-concepts.md). An [interpretation](alcqio-interpretations.md) models $\mathcal T$ if $C^{\mathcal I} \subseteq D^{\mathcal I}$ for every inclusion in $\mathcal T$. Write $\mathcal T \models C \sqsubseteq D$ when the inclusion holds in every model of $\mathcal T$. A concept $C$ is satisfiable relative to $\mathcal T$ if $C^{\mathcal I} \ne \varnothing$ for some model $\mathcal I$ of $\mathcal T$.

A *signature* $\Gamma$ is a finite set of concept, role, and individual names. Write $\mathrm{sig}(\mathcal T)$ for the set of names occurring in $\mathcal T$ and $\mathrm{ALCQIO}(\Gamma)$ for the concepts using only names in $\Gamma$.

## Depends on

- [ALCQIO concepts](alcqio-concepts.md)
- [ALCQIO interpretations](alcqio-interpretations.md)

## Proof depends on

None.

## Sources

- C. Lutz, D. Walther and F. Wolter, “Conservative Extensions in Expressive Description Logics”, *Proceedings of IJCAI 2007*, pp. 453–458, [proceedings PDF](https://www.ijcai.org/Proceedings/07/Papers/071.pdf). §2, the definitions of TBox, model, relative satisfiability and subsumption, and signature, p. 454.
