# Full-period consecutive personal sampling

**Definition.** In full-period consecutive sampling, two or more samples are taken one after another across the entire target period. Their durations may differ; together they cover the period from start to finish without gaps or overlap. A single sample collected throughout the period is instead a full-period continuous single sample.

For a [personal observation](worker-task-window.md), name one worker, one measurand and the target period first. Draw the start and stop times on one clock. Two four-hour samples that meet at noon cover an eight-hour shift; two four-hour samples taken simultaneously do not. The latter are replicates over four hours. Overlapping integrated samples cannot in general be separated into concentration results for the overlaps just because the clock times can be split.

## Choosing a schedule

Choose the design by the question:

- **One integrated sample over the whole shift:** it can estimate the shift mean under an appropriate method, but it cannot locate the high task within the shift.
- **Consecutive samples at task changes:** log every start, stop and change of task. The separate interval results can be combined later with duration weights. A break outside the sampling record remains part of the shift if it is inside the target window.
- **Short or spot readings:** use these to investigate when a process changes. A display read once at the bench cannot stand for the remaining shift without a sampling or constancy assumption. If the display averages over a short response window, record that window rather than calling it instantaneous.

**Where should the inlet go?** Before following the worker from the bench to dispatch, compare the process with the [well-mixed ventilation balance](../../thermodynamics-and-heat-transfer/multizone-building-heat-and-ventilation-balances/ventilation-balance/ventilation-concentration-has-deriv-at.md). A single room concentration assumes mixing; a worker leaning over a localized source and a fixed monitor by a door need not see the same air. Record the ventilation state and keep an area reading as context. Neither the room prediction nor the fixed monitor supplies a missing personal sample.

## Depends on

- [A worker, task, instrument and observation window](worker-task-window.md)

## Proof depends on

None.

## Sources

- [OSHA Technical Manual, Section II, chapter 1 (2023), III.B “On-Site Sampling Plan Adjustments and Sampling Protocol,” III.D “Overview of the Sampling Process,” and IV.D.4, “Full-period, Continuous, Single Sampling” and “Full-period, Consecutive Sampling”](https://www.osha.gov/otm/section-2-health-hazards/chapter-1): the two definitions are in IV.D.4; III.B and III.D address task selection, employee mobility, placement and timing. Here “whole shift” means the actual target window, not a regulatory minimum sampling duration.
- [OpenStax, *Calculus Volume 1*, §5.2, “Properties of the Definite Integral,” equation (5.14)](https://openstax.org/books/calculus-volume-1/pages/5-2-the-definite-integral): apply interval additivity to the constant function one to count elapsed time.
- [Arnold, Shao and Ramachandran (2017), “Evaluating well-mixed room and near-field–far-field model performance under highly controlled conditions,” Introduction, Figures 1a–b and Methods, Table I](https://pmc.ncbi.nlm.nih.gov/articles/PMC11249608/): distinguish the one-box mixing assumption from spatially different sampling locations.
