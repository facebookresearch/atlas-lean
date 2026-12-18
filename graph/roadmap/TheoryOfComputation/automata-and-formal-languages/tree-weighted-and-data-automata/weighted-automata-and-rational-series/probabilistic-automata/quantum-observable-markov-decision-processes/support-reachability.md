# Passing to belief supports preserves finite-time goal reachability

Let $P$ be a finite classical goal POMDP with initial belief $b_0$ and absorbing goal $g$,
identified by an observation made exactly at $g$. Write $U(b)=\{s:b(s)>0\}$ for the support
of a belief. In the belief-support MDP, the agent sees the support instead of the full belief.

**Reachability equivalence.** The following are equivalent:

- Starting at $b_0$, a policy choosing actions from the current belief makes the belief equal to
  the point mass at $g$ with probability one by some finite time.
- Starting at $U(b_0)$, a policy choosing actions from the current support makes the support equal
  to $\{g\}$ with probability one by some finite time in the belief-support MDP.

In each case the policy is a fixed function of the indicated state and there must be one finite
bound on the time for all positive-probability paths under that policy.

## Depends on

- [The belief-support MDP of a classical goal POMDP](belief-support-mdp.md)
- [Belief update](../../../../../../ComputerScience/heuristic-search-and-planning/partially-observable-planning/belief-update.md)

## Proof depends on

- [Updating a belief support after an observation](support-update.md)

## Sources

- Jennifer Barry, Daniel T. Barry and Scott Aaronson, *Quantum POMDPs*, Physical Review A **90**, 032311 (2014), [arXiv:1406.2858v2](https://arxiv.org/abs/1406.2858v2), §IV.B, Lemma 11 (possible observations and support update), Lemmas 12–13 (the two implications) and Figure 3, pp. 10–12.
