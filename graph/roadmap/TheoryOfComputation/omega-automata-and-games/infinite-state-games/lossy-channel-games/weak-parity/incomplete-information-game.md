# Lossy channel game structures with incomplete information

Given a partially specified lossy channel system and a set $C_{\rm obs}\subseteq C$ containing every channel tested or read by process $0$, a game state is $(p,q_0,q_1,w)$. Here $p\in\{0,1\}$ selects the next process, and $(q_0,q_1,w)$ is a system configuration. Either value of $p$ is initial with the initial system configuration. A game step labeled $a$ is a system step of the selected process ($a\in\Sigma_p$); its successor may have either process selected. This defines both strong and weak game steps from the corresponding system steps.

The state observation is $\operatorname{obs}(p,q_0,q_1,w)=(p,q_0,h)$, where $h:C_{\rm obs}\to M\cup\{\varepsilon\}$. When $p=0$, $h(c)$ is the first letter of $w(c)$ if present and $\varepsilon$ otherwise. When $p=1$, every $h(c)$ is $\varepsilon$, even for a nonempty observable channel. The location $q_1$ is not part of the observation.

## Depends on

- [Partially specified lossy channel systems](partially-specified-system.md)
- [Weak steps of a partially specified channel system](weak-step.md)

## Proof depends on

None.

## Sources

- R. Dimitrova and B. Finkbeiner, [“Lossy Channel Games under Incomplete Information”](https://eprints.whiterose.ac.uk/id/eprint/156438/7/sr13.pdf), *EPTCS* 112 (2013), Definition 2 and the observation function, pp. 45–46.
