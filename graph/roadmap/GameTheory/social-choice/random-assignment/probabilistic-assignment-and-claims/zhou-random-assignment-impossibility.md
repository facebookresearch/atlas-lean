# Zhou's random assignment impossibility

With at least three agents and objects and cardinal preferences, no random assignment mechanism is simultaneously ex ante efficient, symmetric and strategy-proof, settling a conjecture of Gale.

**Setting.** Agents $N$ and objects $O$ with $|N|=|O|=n$. Agent $i$ has a von Neumann-Morgenstern utility vector $u_i\in\mathbb{R}^O$. A mechanism $\varphi$ maps each profile $u$ to a bistochastic matrix $\varphi(u)$, row $\varphi_i(u)$ being $i$'s lottery. It is

- ex ante efficient if no bistochastic $Q$ has $u_i\cdot Q_i\ge u_i\cdot\varphi_i(u)$ for all $i$ with strict inequality for some $i$;
- symmetric if $u_i=u_j$ implies $\varphi_i(u)=\varphi_j(u)$;
- strategy-proof if $u_i\cdot\varphi_i(u)\ge u_i\cdot\varphi_i(u'_i,u_{-i})$ for all $i$, $u$ and $u'_i$.

**Theorem (Zhou 1990).** If $n\ge 3$, no mechanism is ex ante efficient, symmetric and strategy-proof.

**Remarks.** The pseudo-market equilibrium is ex ante efficient but manipulable. It is symmetric only for a selection that treats equal agents equally, for example by averaging their lotteries: two identical indifferent agents can receive different bundles at zero prices. Where no agent is indifferent between two objects, random serial dictatorship is symmetric and strategy-proof but not ex ante efficient; with ties this depends on the tie-breaking.

## Expansion

- Restrict to profiles in which agents share an ordinal ranking but differ in cardinal intensities.
- Ex ante efficiency forces trades of probability toward agents with higher relative intensity, and symmetry pins down assignments at symmetric profiles.
- Strategy-proofness requires each agent's expected utility to be monotone in reported intensities in a way incompatible with the efficiency-driven reallocation once three objects are present.

## Depends on

None.

## Proof depends on

None.

## Sources

- Original paper: L. Zhou, On a conjecture by Gale about one-sided matching problems, Journal of Economic Theory 52 (1990), 123–135.
- Related later impossibility in strategy-proof object allocation: A. S. Nesterov, Fairness and efficiency in strategy-proof object allocation mechanisms, Journal of Economic Theory 170 (2017), 145–168: [doi:10.1016/j.jet.2017.05.004](https://doi.org/10.1016/j.jet.2017.05.004).
