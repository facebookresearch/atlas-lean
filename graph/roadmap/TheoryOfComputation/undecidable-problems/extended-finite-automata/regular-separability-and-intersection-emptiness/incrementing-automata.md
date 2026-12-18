# Incrementing automata over numerical predicates

Let $\mathcal P$ be a class of subsets of $\mathbb N$ whose members have finite descriptions. An
incrementing automaton over $\mathcal P$ consists of a finite state set $Q$, a finite input alphabet
$\Sigma$, finitely many edges, an initial state $q_0$ and a finite set $F$ of acceptance pairs
$(q,P)\in Q\times\mathcal P$.

An edge $(p,w,m,q)$ reads the word $w\in\Sigma^*$ and adds $m\in\{0,1\}$ to a single counter. A word
is accepted if it is the concatenation of the edge labels of a path from $(q_0,0)$ to $(q,n)$ such
that $(q,P)\in F$ and $n\in P$ for at least one pair. Predicates are tested at acceptance, not on
edges. Write $\mathcal I(\mathcal P)$ for the class of languages of these automata.

## Depends on

None.

## Proof depends on

None.

## Sources

- R. S. Thinniyam and G. Zetzsche, [“Regular Separability and Intersection Emptiness Are Independent Problems”](https://doi.org/10.4230/LIPIcs.FSTTCS.2019.51), FSTTCS 2019, LIPIcs 150, article 51, §3, Definition 3.1, p. 51:4.
