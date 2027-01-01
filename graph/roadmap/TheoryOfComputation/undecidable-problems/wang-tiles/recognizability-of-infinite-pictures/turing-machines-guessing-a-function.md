# Turing machines on infinite words that guess a function

Let $\Sigma=\{a,b\}$ and let $M_z$ and $L(M_z)\subseteq\Sigma^\omega$ be as on the page on [Turing machines accepting infinite words](turing-machines-on-infinite-words.md). For $g:\mathbb N\to\mathbb N$ let $\langle g\rangle=a^{g(0)}b\,a^{g(1)}b\,a^{g(2)}b\cdots$; this gives each word over $\Sigma$ with infinitely many letters $b$ exactly once. Write $h\upharpoonright k$ for the sequence of the first $k$ values of $h$.

1. Let $R$ be a decidable relation between a natural number and a finite sequence of natural numbers. There is a total computable injection $u:\mathbb N\to\mathbb N$ such that for every $x$

    $$
    L(M_{u(x)})=\begin{cases}\Sigma^\omega&\text{if there is }f:\mathbb N\to\mathbb N\text{ with }R(x,f\upharpoonright k)\text{ for all }k,\\ \emptyset&\text{otherwise.}\end{cases}
    $$

2. Let $R$ be a decidable relation between a natural number and two finite sequences of natural numbers. There is a total computable injection $v:\mathbb N\to\mathbb N$ such that for every $x$ the language $L(M_{v(x)})$ consists of all words with finitely many letters $b$ and of the words $\langle g\rangle$ for which there is $f:\mathbb N\to\mathbb N$ with $R(x,g\upharpoonright k,f\upharpoonright k)$ for all $k$.

The machine guesses each value of $f$ in unary and returns to a marked cell after each unit. So a guess that never ends gives an oscillating run, which does not accept.

## Depends on

- [Nondeterministic Turing machines accepting infinite words](turing-machines-on-infinite-words.md)

## Proof depends on

- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md), for the decision of $R$ on a part of the tape

## Expansion

Compare the construction with the paper of Castro and Cucker cited below.

## Sources

- J. Castro and F. Cucker, *Nondeterministic ω-Computations and the Analytical Hierarchy*, *Zeitschrift für mathematische Logik und Grundlagen der Mathematik* **35** (1989), 333–342 (not read; unverified): background, for the complexity of decision problems for these machines.
- The statement in this form and its proof are derived here.
