# The syntactic equivalences form a forest algebra congruence

Let $L$ be a language of ordered forests over a finite alphabet $A$. On the two sorts of $A^\Delta=(H_A,V_A)$, use [syntactic equivalence of forests](syntactic-equivalence-of-forests.md), denoted $\sim_L^H$, and [syntactic equivalence of contexts](syntactic-equivalence-of-contexts.md), denoted $\sim_L^V$.

Together these relations are a congruence in the two-sorted signature with both insertions. Explicitly, for $s\sim_L^H s'$ and $t\sim_L^H t'$, one has $s+t\sim_L^H s'+t'$. For $p\sim_L^V p'$ and $q\sim_L^V q'$, one has $pq\sim_L^V p'q'$ and $ps\sim_L^H p's'$. Also $s+\square\sim_L^V s'+\square$ and $\square+s\sim_L^V\square+s'$. Here $+$ concatenates ordered forests, juxtaposition of contexts composes by substitution, and $ps$ fills the hole of $p$ with $s$. The constants are the empty forest and the empty context.

For example, a test of $s+u$ against $s'+u$ in a context $p$ is a test of $s$ against $s'$ in the composite context $p(\square+u)$. This is why insertion at the outer forest level is included in the context tests.

## Depends on

- [Syntactic equivalence of forests](syntactic-equivalence-of-forests.md)
- [Syntactic equivalence of forest contexts](syntactic-equivalence-of-contexts.md)

## Proof depends on

None beyond the statement prerequisites.

## Sources

- M. Bojańczyk and I. Walukiewicz, [“Forest algebras”](https://www.labri.fr/perso/igw/Papers/igw-forest2.pdf), in *Logic and Automata: History and Perspectives*, Amsterdam University Press, 2008; in the linked author's copy, Note 3.10 and Lemma 3.12 with its proof (compatibility with both monoid operations, the action, and both insertions).
- M. Bojańczyk, L. Segoufin and H. Straubing, [“Piecewise testable tree languages”](https://arxiv.org/pdf/1208.5129v2), *Logical Methods in Computer Science* 8(3:26), 2012, §3, p. 7, the paragraph defining the two relations and their congruence.
