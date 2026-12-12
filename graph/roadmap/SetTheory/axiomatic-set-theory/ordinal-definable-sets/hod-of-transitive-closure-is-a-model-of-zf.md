# HOD of the transitive closure of a singleton is a model of ZF

Let $r$ be a set and $s = \mathrm{TC}(\{r\})$. Then $\mathrm{HOD}(s)$ is a transitive class model of ZF: it is transitive, contains $s$ and every ordinal, and $\varphi^{\mathrm{HOD}(s)}$ holds for every axiom $\varphi$ of ZF (a schema, one statement for each axiom).

The class $\mathrm{HOD}(s)$ is definable from the parameter $r \in s$. Extensionality and Foundation hold because $\mathrm{HOD}(s)$ is a transitive $\in$-model; Pairing, Union, Power set (through $\mathcal{P}(x) \cap \mathrm{HOD}(s)$), Separation and Replacement follow by applying the closure under definable subsets to sets defined from elements of $\mathrm{HOD}(s)$ and $r$; Infinity holds since $\omega \in \mathrm{HOD}(s)$.

## Depends on

- [Ordinal definable and hereditarily ordinal definable sets from parameters](ordinal-definable-sets-from-parameters.md)
- [Relativization and transitive models of set theory](../transitive-models-and-absoluteness/relativization-and-transitive-models.md)

## Proof depends on

- [Definable subsets of HOD(s) with ordinal definable parameters lie in HOD(s)](definable-subset-of-hod-lies-in-hod.md)

## Sources

- Peter Koepke, *Models of Set Theory I*, lecture notes, University of Bonn, summer semester 2013, Section 19, Theorem 117 and its proof, pp. 72–73 (using the criterion of the source's Theorem 3 for a transitive class to be a model of ZF), <http://www.math.uni-bonn.de/ag/logik/teaching/2013SS/models_of_set_theory_1/Skript.pdf>.
