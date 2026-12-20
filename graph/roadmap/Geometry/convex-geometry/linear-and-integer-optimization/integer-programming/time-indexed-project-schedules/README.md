# Time-indexed project schedules

Start with the allowed times for a job. A row of binary variables records its start, and sums of selected entries record its use of a resource. The final page concerns the makespan objective.

- [Project schedules with integer start windows](project-start-windows.md)
- [Start pulses, cumulative starts and periods of activity](start-pulses-and-activity.md)
- [Binary start variables for project schedules](binary-start-formulation.md)
- [A lower bound from the relaxed terminal start](relaxed-terminal-start.md)

## Scope

The window model requires positive durations and nonempty start windows. The lower bound assumes an upper bound on the optimal makespan and uses two dummy jobs. Arbitrary zero-duration jobs, a duration exceeding the horizon, and the interpretation of a relaxation at a horizon that excludes every feasible schedule are outside these results. A resource-energy estimate would be a separate bound.
