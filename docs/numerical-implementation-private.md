# Numerical implementation: private documentation

This document retains the operational descriptions removed from section 7 of
the public-facing manuscript. It does not provide a public access link and does
not change repository permissions. The current manuscript is identified by
`manuscript/current.json`.

## Current workflow and audit limits

Use [the Spanish quick-start guide](guia_rapida_es.md) and
[the GP preparation guide](gp-workflow-es.md) for maintained entry points.
The script names in the excerpts below identify the preserved reference
programs; they are not a claim that every historical driver has been migrated
or that a fresh remote clone contains all historical evidence.

The individual m=4 and d=-7 replays have documented inputs and coverage checks.
The AB/C formula audits compare the local bounds with the programs. They do
not close the outstanding derivative, interpolation, upstream analytic and
remaining provenance audits. Changing the manuscript presentation does not
create new numerical certificates or validate the remaining cases afresh.
See [the audit status](audit-status.md), [the roadmap](repository-roadmap.md)
and [storage status](storage-status.md).

## Preserved verification instructions

The following TeX excerpt is preserved from `Main_error_bounds_ABC.tex`
before the editorial revision. It records the preliminary search, exact
configuration, GP mesh preparation, Arb recomputation, full-left check and
region-(b),(c) programs, including the conservative GP/Arb differences.

```tex
\subsection{Numerical verification}

The computation follows the proof in four steps. First,
\texttt{01\_select\_all\_X.py} searches for the barrier location.
The screening and refinement scripts select candidate rational pairs
using ordinary floating-point arithmetic. These preliminary outputs
are only used to choose inputs for the interval verification.

Second, the selected $m,d,D,X,t_0,y_0$ and auxiliary parameters
are stored in a JSON configuration. For a new run,
\texttt{prepare\_gp\_run.py} writes the corresponding GP input and
prepares a working copy of \texttt{03\_region\_a.gp} in a separate
output directory. Only paths and execution switches are changed.
The historical configuration files produced by
\texttt{03\_export\_gp\_config.py} are retained with their outputs.
Reading the prepared GP file constructs the adaptive time mesh,
the spatial subdivisions and the fixed-$M$ boundary polygons.
Its CSV files contain the time nodes, sampled values, derivative
bounds and proposed winding numbers.

Third, \texttt{04\_certify\_region\_a.py} recomputes those quantities
with Arb/Acb. It includes the Taylor remainder from
Remark~\ref{rem:fast_E50}, encloses the argument increments and verifies
the inequalities on each complete time cell. A separate run with
\texttt{--full-left-only} checks $x=X$, $y_0\le y\le D$ at the final
time for region (b); checking only the shorter moving left edge would
not suffice here. The configuration is selected through
\texttt{POLYMATH\_CONFIG}, so the same exact parameters are used in
both programs. The GP bounds for $e_A+e_B$ use the cap $1$ even
when a smaller cap is selected, and replace $H_n$ by $1$ on a stripe.
These are conservative choices. Arb recomputes the bounds with the
selected cap and the corner maxima of $H_n$ from
Section~\ref{sec:verification}; the GP error values are not accepted
as interval bounds. For $e_{C,0}$, the region-(a) verifier uses
\eqref{eq:C0_uniform_log} in the ordinate-uniform envelope of
Section~\ref{sec:verification}. On a time cell, it takes the earliest
time and the lowest ordinate, which is attained at the later endpoint.
The region-(b),(c) verifier uses the pointwise bound
\eqref{eq:epsilon_C_local}, with the coarser choice $3.33\sqrt m$.
Thus the two verifiers need not give the same type-$C$ bound.

Finally, \texttt{05\_certify\_regions\_bc.py} checks the left and
right edges, the top and bottom of every finite $M$-block, and the
monotone analytic tail. The JSON reports record the covered integer
range, $M_1$, all boundary clearances and the two tail monotonicity
conditions. The block CSV files provide the bounds for each block.
A calculation is retained only when regions (a), (b) and (c) have all
passed and the configuration agrees with the selected triple.

```

## Preserved batch and data descriptions

The first excerpt identifies the historical batch driver. The second records
the consolidated CSV and its interpretation; the numerical counts and the
distinction between reference pairs and cap-specific searches remain in
the manuscript.

```tex
The driver \path{30_extend_checkpointed_batch.py} checks one character
at a time, saves each completed attempt and records the exact
configuration and code snapshot. It first searches at $D=1$, reuses a
passed certificate for a smaller admissible cap, and otherwise runs a
separate cap-dependent search and interval verification. Failed
candidates are retained in the run history and are excluded from the
retained results.

The file \texttt{certified\_pairs\_m400.csv} records the original
cap-dependent results, source certificates and reuse audits; it is
not replaced by the appendix comparison. Exact decimal $X$ inputs
are also retained for reproduction. The separate search provides
13 additional improvements at $D=3/4$ beyond those obtained by
restricting the reference pairs. These finite searches do not establish
global optimality or a limiting conductor for the method.

```

Exact decimal inputs, the configuration used, source snapshots, covered meshes,
error enclosures and reuse checks must remain associated with each retained
result. Do not replace the original cap-dependent table with the appendix's
reference-pair comparison, and do not treat sampled GP values as certificates.
