# Halting of a tag system

Let $T$ be a [tag system](tag-systems-and-cyclic-tag-systems.md) over a finite alphabet $\mathcal{A} = \{a_1, \dots, a_m\}$ that deletes $d \geq 1$ letters at each step, with appendant $\omega_i \in \mathcal{A}^*$ of the letter $a_i$ for $1 \leq i \leq m$, where $\mathcal{A}^*$ is the set of words over $\mathcal{A}$, the empty word included, and $|\alpha|$ is the length of a word $\alpha$. $T$ is *applicable* to a word $\alpha$ when $|\alpha| \geq d$. In that case $\alpha = a_i \beta \gamma$ for some $1 \leq i \leq m$ and words $\beta$, $\gamma$ with $|\beta| = d - 1$, and $T$ *produces* the word $\gamma \omega_i$ from $\alpha$, written $\alpha \mapsto_T \gamma \omega_i$. Write $\alpha \Rightarrow_T \beta$ when there are words $\gamma_1, \dots, \gamma_n$ with $n \geq 1$, $\gamma_1 = \alpha$, $\gamma_n = \beta$ and $\gamma_j \mapsto_T \gamma_{j+1}$ for $1 \leq j \leq n - 1$. $T$ *halts* on a word $\alpha$ when $\alpha \Rightarrow_T \beta$ for some word $\beta$ with $|\beta| < d$, that is, some word to which $T$ is not applicable. The *halting problem* for $T$ asks, given a word $\alpha \in \mathcal{A}^*$, whether $T$ halts on $\alpha$.

## Remarks

The definition follows the source's Definition 4.1, with its notion of applicability (p. 7), and its definitions of a single step, of a computation in zero or more steps and of halting (p. 8).

Bokov defines a tag system as a triple $T = \langle \mathcal{A}, \mathcal{W}, d \rangle$ in Definition 3.1 (p. 4), and halting and the halting problem for a fixed tag system on p. 5.

## Depends on

- [Tag systems and cyclic tag systems](tag-systems-and-cyclic-tag-systems.md)

## Sources

- E. Zolin, "Undecidability of the problem of recognizing axiomatizations of superintuitionistic propositional calculi", *Studia Logica* 102(5):1021–1039, 2014, [doi:10.1007/s11225-013-9520-5](https://doi.org/10.1007/s11225-013-9520-5); read in the author's final draft of 24 September 2013, linked from his list of publications, in the [Internet Archive](http://web.archive.org/web/20240621085408/http://www.cs.man.ac.uk/~ezolin/pub/zolin_2014_SL.pdf), whose page and theorem numbers are used here: Section 4, Definition 4.1 and the definition of halting, pp. 7–8.
- G. V. Bokov, "Undecidability of the problem of recognizing axiomatizations for propositional calculi with implication", *Logic Journal of the IGPL* 23(2):341–353, 2015, [doi:10.1093/jigpal/jzu047](https://doi.org/10.1093/jigpal/jzu047); read as [arXiv:1407.7010v1](https://arxiv.org/abs/1407.7010v1), the only arXiv version, titled there *Undecidability of the problem of recognizing axiomatizations for implicative propositional calculi*, whose page and theorem numbers are used here: Section 3.1, Definition 3.1 and the halting problem, pp. 4–5.
