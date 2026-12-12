# Syntactic equivalence of forest contexts

Let $A$ be a finite alphabet and $L\subseteq H_A$ a language of ordered $A$-forests. For one-hole contexts $p,q\in V_A$, define

$$
p\sim_L^V q\quad\Longleftrightarrow\quad
\text{for every forest }s\in H_A,\quad ps\sim_L^H qs,
$$

where $\sim_L^H$ is [syntactic equivalence of forests](syntactic-equivalence-of-forests.md). Thus contexts are compared by their action on **every** forest, including the empty forest, with results compared up to forest equivalence. This is an equivalence relation on contexts.

## Depends on

- [Syntactic equivalence of forests](syntactic-equivalence-of-forests.md)

## Proof depends on

None.

## Sources

- M. Bojańczyk, L. Segoufin and H. Straubing, [“Piecewise testable tree languages”](https://arxiv.org/pdf/1208.5129v2), *Logical Methods in Computer Science* 8(3:26), 2012, §3, p. 7, the paragraph defining the two relations.
- M. Bojańczyk and I. Walukiewicz, [“Forest algebras”](https://www.labri.fr/perso/igw/Papers/igw-forest2.pdf), in *Logic and Automata: History and Perspectives*, Amsterdam University Press, 2008; Definition 3.11 in the linked author's copy.
