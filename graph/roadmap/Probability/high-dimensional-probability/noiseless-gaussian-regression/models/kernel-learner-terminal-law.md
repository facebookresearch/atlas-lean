# Finite kernel learner and terminal-tagged success

Fix a dimension $d$, a memory size $M$ and a horizon $T$. A state is one of the $2^M$ elements of $\{0, 1, \dots, 2^M - 1\}$; an action is a stop bit (true meaning stop) together with a state; a terminal tag is a terminal time in $\{0, 1, \dots, T\}$ together with a state; and an observation is a row in $\mathbb R^d$ together with a real label. A finite kernel learner for a single fixed seed consists of

- a probability mass function on actions at time zero, before any observation;
- for each row index $i < T$, each active state and each observation, a probability mass function on actions (the transition at index $i$ reads row $i$ at time $i + 1$);
- for each terminal tag, a probability measure of outputs on the unit sphere of $\mathbb R^d$.

The transitions are not required to be measurable in the observation.

## Remarks

The source's claims beyond the statement above. Other pages state them as follows.

- An action at time $t$ that stops tags its state with $t$, and one that continues leaves its state active ([destination of an action](../destination.md)); a stopped branch takes no further transition ([one step](../step.md)); the run uses the initial action at time zero and then the observations in increasing row order ([run](../run.md)); and a branch still active at the horizon receives terminal time $T$ ([terminal tag](../terminal-tag.md)).
- Each row is paired with its exact label against the fixed unit signal ([labelled rows](../labelled-rows.md)), and for a fixed observation array the terminal output measures are mixed against the law of the run at the horizon, retaining the terminal time and state ([joint law](../joint-law.md)).
- The success event consists of the tagged outputs whose tags are allowed and whose angular error is at most $\varepsilon$ ([success event](../success-event.md)). Its mass at fixed seed, signal and rows ([conditional success](../conditional-success.md)) is lower-integrated over the uniform sphere and independent standard Gaussian rows ([fixed-seed success](../uniform-success.md), [at a given terminal time](../uniform-fixed-success.md)), and these values are lower-integrated over the seed law ([seeded success](../seeded-success.md), [at a given terminal time](../seeded-fixed-success.md)).
- In the pointwise branch the lower integral for a fixed signal is taken against the seed–rows product measure ([pointwise seeded success](../seeded-pointwise-success.md)), with a separate joint almost-everywhere measurability condition ([joint success measurability](../joint-success-measurable.md)).
- The reference measure on observations is standard Gaussian row measure times Lebesgue label measure ([observation reference](../observation-reference.md)), and a rule is completed when its transition atoms are almost-everywhere measurable against it ([completed rules](../completed-rules.md)).

## Sources

- [Pinned model definitions](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/ProjectionMoments.lean#L120-L310)
