# GSOS rules are natural transformations

The GSOS format of structural operational semantics has a categorical reading: an image-finite set of GSOS rules is the same thing as a natural transformation of a fixed type, which makes the format's good properties follow from naturality.

Let $\Sigma$ be a signature of operators with arities, $TX$ the set of $\Sigma$-terms over variables $X$, and $A$ a finite set of actions. A *GSOS rule* has the form

$$\frac{\{x_i \xrightarrow{a} y^a_{ij}\}_{1 \le i \le n,\ a \in A_i,\ 1 \le j \le m^a_i} \qquad \{x_i \stackrel{b}{\nrightarrow}\}_{1 \le i \le n,\ b \in B_i}}{\sigma(x_1, \dots, x_n) \xrightarrow{c} t}$$

where $\sigma$ has arity $n$, $A_i, B_i \subseteq A$, the variables $x_i$ and $y^a_{ij}$ are all distinct, and they are the only variables occurring in the term $t$. Positive premises say an argument can move, negative premises say it cannot. A set of rules is *image finite* if there are finitely many rules for each operator and each action. Each image-finite set $R$ of rules defines, for every set $X$, a map

$$[\![R]\!]_X \colon \coprod_{\sigma \in \Sigma} \big(X \times (\mathcal{P}_{\mathrm{fin}}X)^A\big)^{\mathrm{ar}(\sigma)} \to (\mathcal{P}_{\mathrm{fin}}TX)^A,$$

putting $t$ in the $c$-component of the value at $\sigma((x_1, \beta_1), \dots, (x_n, \beta_n))$ when some renamed rule of $R$ has its positive premises' targets for $a$ in $\beta_i(a)$ and $\beta_i(b) = \emptyset$ for its negative premises.

**Theorem (Turi and Plotkin).** For a finite set $A$ of actions and a signature $\Sigma$, over a fixed countably infinite set of variables, there is a correspondence between image-finite sets of GSOS rules and natural transformations of the type above, given by $R \mapsto [\![R]\!]$; it is one-to-one up to equivalence of rule sets (sets of rules proving the same rules).

Writing $\Sigma$ also for the functor $X \mapsto \coprod_\sigma X^{\mathrm{ar}(\sigma)}$ and $BX = (\mathcal{P}_{\mathrm{fin}}X)^A$ for the behaviour functor, a GSOS rule set is a natural transformation $\Sigma(\mathrm{Id} \times B) \Rightarrow BT$. In general, for endofunctors $\Sigma$ and $B$ on a cartesian category with $\Sigma$ freely generating a monad $T$, an *abstract GSOS rule* is a natural transformation $\rho \colon \Sigma(\mathrm{Id} \times B) \Rightarrow BT$. Distinctness of the variables is what makes $[\![R]\!]$ natural, that is, compatible with renamings that identify variables; for infinite $A$ the correspondence is not established by this result.

## Depends on

- [Coalgebra of a set endofunctor and behavioural equivalence](coalgebra-of-a-set-endofunctor.md)

## Proof depends on

- [Coalgebra of a set endofunctor and behavioural equivalence](coalgebra-of-a-set-endofunctor.md)

## Expansion

Needs a page for the free monad on a signature functor (terms over variables) and a page for labelled transition systems as $(\mathcal{P}_{\mathrm{fin}}X)^A$-coalgebras; the equivalence of rule sets (provability of rules) needs its own definition page following the cited notion.

## Sources

- D. Turi and G. Plotkin, "Towards a mathematical operational semantics", LICS 1997, 280–291, [doi:10.1109/LICS.1997.614955](https://doi.org/10.1109/LICS.1997.614955), open copy [Edinburgh Research Archive](https://era.ed.ac.uk/handle/1842/215), [PDF](https://era.ed.ac.uk/bitstreams/43947d9f-ee38-46c0-b2e8-aec1c8229168/download): Section 1, rule format (3), Condition 1.1, Definition 1.1 (GSOS rule), Theorem 1.1 (GSOS is natural) with its proof and the remark on infinite $A$; Section 2 (the behaviour functor and the free monad $T$); Section 3, abstract GSOS rules (8) and Proposition 3.1.
