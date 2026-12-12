# Real halting does not decide boundedness of analytic-machine output

No Blum–Shub–Smale (BSS) machine with the real halting oracle $\mathbb H$ decides the boundedness problem $\mathbb B$ for analytic machines. More precisely,

$$
\mathbb H^{\mathbb H}\preceq\mathbb B.
$$

Here $\mathbb H^{\mathbb H}$ is the halting problem for BSS machines with oracle $\mathbb H$. The reduction $\preceq$ is BSS many-one: a total BSS-computable map, without an oracle, takes instances of this iterated halting problem to instances of boundedness, preserving both membership and nonmembership.

## Proof idea

Gärtner and Ziegler use Cucker’s normal form: there is a BSS-decidable set $W$ such that $\vec x\in\mathbb H^{\mathbb H}$ exactly when some natural number $y$ satisfies $(\vec x,y,z)\in W$ for every natural number $z$. For each $y=1,2,\ldots$ in turn, their machine searches for a counterexample $z$. It prints $y$ and advances only when it finds one. If $\vec x\in\mathbb H^{\mathbb H}$, the search at the first successful witness $y$ never ends, so the output is finite. Otherwise it prints every $y$, so the output is unbounded.

The proof uses two different facts: the normal form supplies the reduction, while the undecidability of iterated real halting with oracle $\mathbb H$ rules out a boundedness decider with that oracle.

## Depends on

- [The boundedness problem for analytic machines](boundedness-problem.md)
- [Blum-Shub-Smale machines and their halting problems](blum-shub-smale-machines-their-halting-problems.md)

## Proof depends on

- [Cucker’s characterization of semidecidability relative to real halting](cucker-real-halting-normal-form.md)
- [Iterated real halting is undecidable with the real halting oracle](iterated-real-halting-undecidable-with-real-halting.md)

## Sources

- T. Gärtner and M. Ziegler, [*Real Analytic Machines and Degrees: A Topological View on Algebraic Limiting Computation*](https://arxiv.org/abs/1006.0398v3), *Logical Methods in Computer Science* 7(3:11), 2011, §3.1, Proposition 3.2(b) and its proof, p. 14.
