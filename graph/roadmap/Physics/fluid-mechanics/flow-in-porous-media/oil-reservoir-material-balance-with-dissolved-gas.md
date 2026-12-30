# Oil reservoir material balance with dissolved gas

Consider an oil reservoir with no aquifer, constant pore volume $V_p$ and constant water volume $W$, initial stock-tank oil $N > 0$,
initial free gas $G_{fi} \ge 0$ and initial solution gas-oil ratio $R_{si}$, and formation volume factors $B_o(p), B_g(p) > 0$ and
solution ratio $R_s(p) \ge 0$ on a declared domain, in common units. After producing oil $0 \le N_p \le N$ and total gas $G_p \ge 0$,
the remaining free gas is $G_f = N R_{si} + G_{fi} - G_p - (N - N_p) R_s(p)$, and the volume balance is

$$V_p - W = (N - N_p) B_o(p) + G_f B_g(p) = N B_{oi} + G_{fi} B_{gi},$$

which is equivalent to the material-balance residual
$(N - N_p) B_o + (N R_{si} + G_{fi} - G_p - (N - N_p) R_s) B_g - N B_{oi} - G_{fi} B_{gi} = 0$. Only histories with $N - N_p \ge 0$ and
$G_f \ge 0$ are admissible. Phase-equilibrium models for $B_o$, $B_g$ and $R_s$ are outside this result.

## Depends on

## Proof depends on

## Remarks

The source's claims beyond the statement above. Mohammed (pp. 2–5, (11-1), (11-3)–(11-4)) gives the initial oil and gas-cap
volumes as $N B_{oi}$ and $m N B_{oi} = G B_{gi}$, where $G$ is $G_{fi}$ here and $m$ is the initial cap-to-oil volume ratio.
Their sum fills $V_p(1-S_{wi})$, with $S_{wi}$ the initial water saturation and $W = V_p S_{wi}$. The residual takes this
initial filling as given and measures current minus initial hydrocarbon volume.

Mohammed (pp. 5–6, (11-5)–(11-7)) assigns $(N-N_p)B_o$ to the remaining oil and uses $B_g$ for both the gas cap and the gas
released by the oil. Equation (11-6) assumes no production from the cap. In (11-7), the initial dissolved gas $N R_{si}$ enters
positively. Both the gas produced, $N_p R_p$ with cumulative gas-oil ratio $R_p$, and the gas still dissolved, $(N-N_p)R_s$,
enter negatively. The gas factors are in barrels per standard cubic foot (p. 6), not per stock-tank barrel as printed for
$B_{gi}$ on p. 2.

Mohammed (p. 8, (11-13)) solves for $N$ with $N_p B_o + (G_p-N_p R_s)B_g$ as withdrawal, opposite in sign to its contribution
to the residual. The production-only model here has no injection and no change in water or pore volume (pp. 7–8, (11-8)–(11-12)).
It uses total $G_p$ directly, without needing the ratio in $G_p=R_p N_p$ (11-14) when $N_p=0$.

Riddle (p. 1, reservoir fluids and material balance) counts gas production without assigning it to a zone, as in the lumped
balance for $G_f$ here. Riddle's initial stocks $G_{fgi}$ and $N_{foi}$ correspond to $G_{fi}$ and $N$ here, but $W$
there denotes water at surface conditions. The comparison takes the initial and current vaporized oil-gas ratios $R_{vi}$
and $R_v$ to be zero.

## Sources

- Muneef Mahjoob Mohammed, [*Applied Reservoir Engineering II*, Lecture 6](https://uomosul.edu.iq/petroleumengineering/wp-content/uploads/sites/10/2026/09/Lecture-6.pdf),
  University of Mosul, 2025–2026, pp. 2–8, Fig. 1 and (11-1)–(11-14).
- James Riddle, [*Reservoir Engineering – Primary Recovery*](https://csee.engr.utexas.edu/images/pdfs/Reservoir_Engineering.pdf),
  University of Texas at Austin, PDF modified 14 December 2017, p. 1, reservoir fluids and material balance equation.
- R. J. Schilthuis, Active oil and reservoir energy, *Transactions of the AIME* 118 (1936) 33–52 (not read; unverified).
