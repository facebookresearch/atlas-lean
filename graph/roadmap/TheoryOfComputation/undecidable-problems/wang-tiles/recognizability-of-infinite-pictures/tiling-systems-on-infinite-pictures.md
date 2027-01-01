# Tiling systems and their acceptance conditions on infinite pictures

A tiling system reads an infinite two-dimensional picture by labelling its positions with states so that every $2\times2$ block is an allowed tile; the Büchi, Muller, A- and E-conditions say which runs accept.

Let $\Sigma$ be a finite alphabet and $\hat\Sigma=\Sigma\cup\{\#\}$, with $\#\notin\Sigma$ a border letter. An *$\omega$-picture* over $\Sigma$ is a map $p\colon\omega\times\omega\to\hat\Sigma$ with $p(i,0)=p(0,i)=\#$ for every $i\in\omega$ and $p(i,j)\in\Sigma$ for all $i,j\ge1$; the set of $\omega$-pictures over $\Sigma$ is written $\Sigma^{\omega,\omega}$.

A *tiling system* is a triple $\mathcal A=(Q,\Sigma,\Delta)$ with $Q$ a finite set of states and $\Delta\subseteq(\hat\Sigma\times Q)^4$ a finite set of tiles, each a $2\times2$ block of letter-state pairs. A *run* of $\mathcal A$ on an $\omega$-picture $p$ is a map $\rho\colon\omega\times\omega\to Q$ such that, for all $i,j\in\omega$, the block whose bottom row is $\bigl((p(i,j),\rho(i,j)),(p(i+1,j),\rho(i+1,j))\bigr)$ and whose top row is $\bigl((p(i,j+1),\rho(i,j+1)),(p(i+1,j+1),\rho(i+1,j+1))\bigr)$ is a tile of $\Delta$.

For $F\subseteq Q$, the $\omega$-picture languages *A-recognized*, *E-recognized* and *Büchi-recognized* by $(\mathcal A,F)$, written $L_A(\mathcal A,F)$, $L_E(\mathcal A,F)$ and $L_B(\mathcal A,F)$, are the sets of $\omega$-pictures $p$ that have a run $\rho$ with $\rho(v)\in F$ for every position $v\in\omega\times\omega$, for at least one position, or for infinitely many positions, respectively. For a family $\mathcal F$ of subsets of $Q$, the language *Muller-recognized* by $(\mathcal A,\mathcal F)$ is the set of $\omega$-pictures with a run $\rho$ whose set of states that occur infinitely often in $\rho$ belongs to $\mathcal F$. A pair $(\mathcal A,F)$ is a *Büchi tiling system*. A language of $\omega$-pictures is *Büchi-recognizable* (*E-recognizable*, *A-recognizable*) if some tiling system with a set of states $F$ Büchi-recognizes (E-recognizes, A-recognizes) it.

A tiling system $\mathcal A=(Q,\Sigma,\Delta)$ is *deterministic* if, for every $\omega$-picture $p$: at most one choice of states at $(0,0)$, $(1,0)$, $(0,1)$ and $(1,1)$ forms, with the letters of $p$ there, a tile of $\Delta$; for all $i,j\in\omega$ and all states at $(i,j)$, $(i+1,j)$ and $(i,j+1)$, at most one state at $(i+1,j+1)$ makes the block at $(i,j)$ a tile; and, for every state $q$ at $(0,j)$, at most one state at $(0,j+1)$ occurs together with $q$ in a tile of the block at $(0,j)$, respectively, for every state $q$ at $(i,0)$, at most one state at $(i+1,0)$ occurs together with $q$ in a tile of the block at $(i,0)$. This reading of the source's "determined" is a convention of this page.

The set $\Sigma^{\omega,\omega}$ carries the topology it has as a subspace of $\hat\Sigma^{\omega\times\omega}$ with the product of the discrete topologies on $\hat\Sigma$; a basic open set is the set of pictures with prescribed letters at finitely many positions.

For $\Sigma=\{a,b\}$, $T_z$ is the Büchi tiling system of index $z\in\mathbb N$ in a fixed effective numbering of the Büchi tiling systems over $\Sigma$, and $L_B(T_z)$ is the language it Büchi-recognizes.

## Depends on

- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md), for effective numberings

## Proof depends on

None.

## Sources

- O. Finkel, "Highly Undecidable Problems about Recognizability by Tiling Systems", *Fundamenta Informaticae* 91(2):305–323, 2009, doi:[10.3233/FI-2009-0045](https://doi.org/10.3233/FI-2009-0045) (not read; unverified); read in arXiv:0811.3704v1, whose numbering is used here: Section 2 and Definition 2.1, Section 4 for the topology, Section 5 before Lemma 5.4 for the numbering, and the paragraph before Theorem 5.13 for deterministic tiling systems, after Altenbernd, Thomas and Wöhrle.
- J.-H. Altenbernd, W. Thomas and S. Wöhrle, "Tiling Systems over Infinite Pictures and Their Acceptance Conditions", in *Developments in Language Theory (DLT 2002)*, Lecture Notes in Computer Science 2450, Springer, 2003 (not read; unverified).
