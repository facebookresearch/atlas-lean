# Updating a belief support after an observation

In a finite classical goal POMDP let $b$ be any belief, $U=\{s:b(s)>0\}$ its support, $a$ an
action and $o$ an observation. Write $T$ for the state transition probabilities and $O$ for the
observation probabilities given the new state and action. Form the candidate successor of the
belief-support MDP:

$$
F(U,a,o)=\left\{s': O(o\mid s',a)\sum_{s\in U}T(s'\mid s,a)>0\right\}.
$$

Then $o$ has positive probability given $b$ and $a$ if and only if $F(U,a,o)$ is nonempty.
In that case the updated belief $b'$ has support exactly $F(U,a,o)$. No posterior is required
for an impossible observation.

## Depends on

- [The belief-support MDP of a classical goal POMDP](belief-support-mdp.md)
- [Belief update](../../../../../../ComputerScience/heuristic-search-and-planning/partially-observable-planning/belief-update.md)

## Proof depends on

None.

## Sources

- Jennifer Barry, Daniel T. Barry and Scott Aaronson, *Quantum POMDPs*, Physical Review A **90**, 032311 (2014), [arXiv:1406.2858v2](https://arxiv.org/abs/1406.2858v2), §II.B, equations (3)–(5); §IV.B, Definition 7 and Lemma 11, pp. 10–11.
