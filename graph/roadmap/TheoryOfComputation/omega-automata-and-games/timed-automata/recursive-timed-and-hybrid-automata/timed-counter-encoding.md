# Encoding the instruction count and two counters in a timed game

After $k$ instructions of a two-counter machine have been simulated, let $c$ and $d$ be its two counter values, with $k,c,d\in\mathbb N$. In the time-bounded reduction the valuation at entry to the next instruction component is

$$
 x=\frac{1}{2^{k+c}3^{k+d}},\qquad y=\frac{1}{2^k},\qquad z=0.
$$

Here $k$ counts executed instructions, not labels in the program. The location records which instruction is next. In the three-clock construction $z$ enforces urgency, so no time can pass at a location with invariant $z=0$. In the four-stopwatch construction a fourth variable $u$ is working storage; the encoding puts no condition on its value at entry.

## Worked example

Write $\alpha=x$ and $\beta=y$ at entry. To simulate an increment of $c$, the instruction component first divides $y$ by $2$ and then $x$ by $12$. Its intended exit valuation is $(\alpha/12,\beta/2,0)$ on $(x,y,z)$: both the instruction count and $c$ have increased by one, while $d$ is unchanged.

## Depends on

- [Recursive hybrid automata and their reachability games](recursive-hybrid-automata-and-their-reachability.md)

## Proof depends on

None.

## Sources

- S. N. Krishna, L. Manasa and A. Trivedi, [“Improved Undecidability Results for Reachability Games on Recursive Timed Automata”](https://doi.org/10.4204/EPTCS.161.21), *GandALF 2014*, EPTCS 161, pp. 245–259. Definition 3 and the proofs of Lemmas 1–2, §§4.1–4.2, especially pp. 253–254 and 257, Figures 3–4.
