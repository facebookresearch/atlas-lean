# Ching's characterization of the uniform rule

In the problem of dividing a fixed amount among agents with single-peaked preferences, the uniform rule is the only rule that is strategy-proof, efficient and treats agents with identical preferences identically.

**Setting.** Let $N=\{1,\dots,n\}$ with $n\ge 2$, an amount $M>0$, and the domain $\mathcal S$ of single-peaked preferences on $[0,M]$ as in [Uniform rule for the division problem](uniform-rule-division-problem.md). A *rule* $\varphi$ assigns to each profile $R\in\mathcal S^N$ an allocation $\varphi(R)\in\mathbb R_+^N$ with $\sum_i\varphi_i(R)=M$. It is *strategy-proof* if $\varphi_i(R)\,R_i\,\varphi_i(R'_i,R_{-i})$ for all $i$, $R$ and $R'_i$; *efficient* if $\varphi(R)$ is Pareto optimal; and *symmetric* if $R_i=R_j$ implies

$$
\varphi_i(R)=\varphi_j(R).
$$

**Theorem (Ching 1994).** A rule on $\mathcal S^N$ is strategy-proof, efficient and symmetric if and only if it is the uniform rule. This strengthens Sprumont's characterization, which used anonymity in place of symmetry.

## Expansion

- Efficiency forces all agents to receive at most their peaks under excess demand and at least their peaks under excess supply.
- Strategy-proofness makes the share of an agent a best one in the menu of shares that this agent can attain given the other reports. By itself it allows a menu of only two shares. Use efficiency and symmetry as well to show that the menu is an interval and that the share depends on the own preference only through its peak.
- Symmetry gives equal shares directly only to agents with identical preferences. Combined with strategy-proofness and efficiency it gives them to agents with equal peaks, and this extends to the common cap or floor of the uniform rule.
- Check that the uniform rule satisfies the three axioms.

## Depends on

- [Uniform rule for the division problem](uniform-rule-division-problem.md)

## Proof depends on

- [Uniform rule for the division problem](uniform-rule-division-problem.md)

## Sources

- [Ching (1994), An alternative characterization of the uniform rule, Social Choice and Welfare 11, 131-136](https://doi.org/10.1007/bf00179209)
