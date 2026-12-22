# Reachability in branching vector addition systems

Let $d$ be a nonnegative integer, let $Q$ be a finite nonempty set of states, and let $\mathbb N$ include zero. A $d$-dimensional branching vector addition system with states (BVASS) has finite sets of unary rules $(q,u,r)\in Q\times\mathbb Z^d\times Q$ and split rules $(q,r,s)\in Q^3$. The variant with full zero tests may also have a finite set of test rules $(q,r)\in Q^2$. Configurations are pairs $(q,v)\in Q\times\mathbb N^d$, and vector addition is coordinatewise.

Given a root configuration $(q_0,v_0)$ and a set $F\subseteq Q$ of allowed leaf states, a reachability witness is a finite rooted tree of configurations. Its root is $(q_0,v_0)$, and every leaf is labeled $(f,\mathbf 0)$ for some $f\in F$, where $\mathbf 0$ is the zero vector. Each internal node labeled $(q,v)$ has the children of one applicable rule: a unary rule $(q,u,r)$ gives one child $(r,v+u)$ if $v+u\in\mathbb N^d$; a split rule $(q,r,s)$ gives two children $(r,v_1)$ and $(s,v_2)$ for some $v_1,v_2\in\mathbb N^d$ with $v_1+v_2=v$; and a full zero test $(q,r)$ gives one child $(r,\mathbf 0)$ only when $v=\mathbf 0$. The two children of a split may have equal labels. The reachability problem asks whether a witness exists for the given system, root state $q_0\in Q$ with $v_0=\mathbf 0$, and leaf-state set $F$.

## Depends on

None.

## Proof depends on

None.

## Sources

- R. Lazić and S. Schmitz, "Nonelementary Complexities for Branching VASS, MELL, and Extensions", ACM Transactions on Computational Logic 16(3), article 20 (2015), arXiv:1401.6785v3, §§3.1.1–3.1.2, 3.2.1, and 3.3.2.
