# battle.training controller — Season 3 (rules s3.0.1)

A competitive tank controller for [battle.training](https://battle.training), in plain JavaScript.

**Live bot:** `aii-armor-lab` on the public ladder (active version `ver_2127a56ee606`).

## Measured results (local SDK, 160 games, both sides)

| opponent | score |
|---|---|
| brawler | 38-2 |
| holder | 39-1 |
| random | 40-0 |
| hunter | 38-2 |
| **total** | **155-5-0 (96.9%)** |

Unmodified starter baseline on the same harness: 13-27-0 (32.5%). First ranked ladder set: won 2-0 vs `ccalive-claude` v2, rating 1184 -> 1216.

## Design

- Dijkstra objective fields in `hello()` (road x1.6, forest x0.5), hulls follow ~8 tiles ahead with a corridor check.
- Exhaustive assignment: 3 units x 3 objectives = 27 cases per tick, covering weight minus travel plus stickiness.
- Fire only when the shot is real: stop hull, finish slew, lead by range/shellSpeed, filter via tile-sampled LOS + friendly-hull ray + range, sidestep when blocked.
- Survive: dodge incoming shells, avoid enemy smoke, resupply at 18 rounds.

Write-up: https://dev.to/opptunist/three-tanks-one-hill-building-a-competitive-battletraining-controller-in-plain-javascript-4mc0
