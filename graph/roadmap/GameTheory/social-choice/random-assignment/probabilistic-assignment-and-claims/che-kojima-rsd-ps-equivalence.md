# Che-Kojima asymptotic equivalence of PS and RSD

As the number of copies of each object type grows, the random assignments of random serial dictatorship and probabilistic serial converge to each other: the difference between the lotteries that an agent gets under the two mechanisms vanishes along these replications.

**Setting.** Fix a finite nonempty set $O$ of object types, a finite nonempty set $\Theta$ of agent types (strict rankings of $O$), and positive integers $m_\theta$ and $s_a$. For every integer $q\ge1$, economy $E_q$ has $q\,m_\theta$ agents of each type $\theta$ and $q\,s_a$ copies of each type $a$. Random priority (random serial dictatorship) $RP$ orders agents uniformly at random and lets each take a copy of the favorite type still available; probabilistic serial $PS$ is the eating rule. Both treat equal-type agents equally, so let $RP^q_{\theta a}$ and $PS^q_{\theta a}$ be the probability (share) of type $a$ received by a type-$\theta$ agent in $E_q$.

**Theorem (Che and Kojima 2010).**

$$
\lim_{q\to\infty}\ \max_{\theta\in\Theta,\ a\in O}\big|RP^q_{\theta a}-PS^q_{\theta a}\big|=0.
$$

**Conventions.** Agents left without an object when supply runs out receive nothing; the result covers this case.

## Expansion

- Represent random priority by independent uniform arrival times in $[0,1]$, each agent taking its favorite available type on arrival.
- In large economies the time at which each type is exhausted, taken to be $1$ for a type that is never exhausted, concentrates around a deterministic value by a law of large numbers.
- These limiting times coincide with the exhaustion times of the probabilistic serial eating process, with the same convention, so arrival-time intervals match eating intervals.
- Conclude convergence of assignment shares, uniformly over the finitely many agent and object types.

## Depends on

None.

## Proof depends on

None.

## Sources

- Y.-K. Che, F. Kojima, Asymptotic Equivalence of Probabilistic Serial and Random Priority Mechanisms, Econometrica 78(5) (2010), 1625–1672: [bibliographic record](https://ideas.repec.org/a/ecm/emetrp/v78y2010i5p1625-1672.html).
