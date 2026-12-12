# Syntactic equivalence of forests

Let $A$ be a finite alphabet and $L\subseteq H_A$ a language of ordered $A$-forests. For $s,t\in H_A$, define

$$
s\sim_L^H t\quad\Longleftrightarrow\quad
\text{for every one-hole context }p\in V_A,\quad ps\in L\ \Longleftrightarrow\ pt\in L.
$$

Here $ps$ is substitution into the hole, and $V_A$ includes the empty context $\square$ and contexts whose hole has no parent. For instance, $\square+u$ tests $s+u$ against $t+u$. The relation is an equivalence: membership answers agree with themselves, can be compared in either order, and pass through an intermediate forest.

## Depends on

- [Forest algebra](forest-algebra.md)

## Proof depends on

None.

## Sources

- M. Bojańczyk, L. Segoufin and H. Straubing, [“Piecewise testable tree languages”](https://arxiv.org/pdf/1208.5129v2), *Logical Methods in Computer Science* 8(3:26), 2012, §§2–3, the context operations and the paragraph following the definition of recognition.
- M. Bojańczyk and I. Walukiewicz, [“Forest algebras”](https://www.labri.fr/perso/igw/Papers/igw-forest2.pdf), in *Logic and Automata: History and Perspectives*, Amsterdam University Press, 2008; Definition 3.11 in the linked author's copy.
