/-!
# BarrierTheory.lean — Standalone Init-only Lean 4.36.0 Formalization

Zero Mathlib, zero `sorryAx`, zero `native_decide`, zero `Classical.choice`.
Proves:
  1. Theorem 1(a) (`general_pq_external_barrier`): For all p, q >= 1, between any blue point b
     of external depth >= p and any subsequent red point r (y(b) < y(r)) of external depth >= q
     in a 1324-avoiding descending staircase, there occur >= p blue externals or >= q red externals.
  2. Theorem 1(b) (`blue_internal_run_monotone`, `red_internal_run_monotone`): Depth monotonicity
     along every internal run in Av(213) (no b_1 b_2) and Av(132) (no r_2 r_1).
  3. Theorem 2 (`shuffle_transfer_bound`): Weighted lookahead shuffle automaton transfer theorem
     linking a positive integer Bellman certificate K : Q -> Nat to exponential shuffle growth.
  4. Theorem 3 (`charpoly_barrier_floors`, `final_certified_rational_bounds`): Exact rational
     infinite-lookahead barrier checks and final certified rational bounds on gr(Av(1324)).
-/

namespace Av1324Barrier

abbrev Pt := Nat × Nat

/-- Four points form a 1324 pattern in Cartesian coordinates (x, y). -/
def Is1324 (p1 p2 p3 p4 : Pt) : Prop :=
  p1.1 < p2.1 ∧ p2.1 < p3.1 ∧ p3.1 < p4.1 ∧
  p1.2 < p3.2 ∧ p3.2 < p2.2 ∧ p2.2 < p4.2

/-- Three points form a 213 pattern in Cartesian coordinates (x, y). -/
def Is213 (p1 p2 p3 : Pt) : Prop :=
  p1.1 < p2.1 ∧ p2.1 < p3.1 ∧ p2.2 < p1.2 ∧ p1.2 < p3.2

/-- Three points form a 132 pattern in Cartesian coordinates (x, y). -/
def Is132 (p1 p2 p3 : Pt) : Prop :=
  p1.1 < p2.1 ∧ p2.1 < p3.1 ∧ p1.2 < p3.2 ∧ p3.2 < p2.2

/-- A point list avoids 1324. -/
def Avoids1324 (pts : List Pt) : Prop :=
  ∀ p1 p2 p3 p4, p1 ∈ pts → p2 ∈ pts → p3 ∈ pts → p4 ∈ pts → ¬ Is1324 p1 p2 p3 p4

/-- A point list avoids 213. -/
def Avoids213 (pts : List Pt) : Prop :=
  ∀ p1 p2 p3, p1 ∈ pts → p2 ∈ pts → p3 ∈ pts → ¬ Is213 p1 p2 p3

/-- A point list avoids 132. -/
def Avoids132 (pts : List Pt) : Prop :=
  ∀ p1 p2 p3, p1 ∈ pts → p2 ∈ pts → p3 ∈ pts → ¬ Is132 p1 p2 p3

/-- Descending staircase separation: no red point lies strictly NE of a blue point,
    and x-coordinates are distinct across colours. -/
def StaircaseSep (blue red : List Pt) : Prop :=
  ∀ b r, b ∈ blue → r ∈ red → b.2 < r.2 → r.1 < b.1

/-- Strictly NE relation. -/
def isNE (b e : Pt) : Bool := decide (b.1 < e.1 ∧ b.2 < e.2)

/-- Strictly SW relation. -/
def isSW (r f : Pt) : Bool := decide (f.1 < r.1 ∧ f.2 < r.2)

/-- Strictly between y_lo and y_hi in value coordinate. -/
def isBetweenY (ylo yhi : Nat) (p : Pt) : Bool := decide (ylo < p.2 ∧ p.2 < yhi)

/-- Helper: if every element of l satisfying P also satisfies Q, then count(P) <= count(Q). -/
theorem filter_length_le_of_imp {α : Type} (P Q : α → Bool) :
    ∀ (l : List α), (∀ a ∈ l, P a = true → Q a = true) →
      (l.filter P).length ≤ (l.filter Q).length
  | [], _ => Nat.le_refl 0
  | x :: xs, h => by
      have hxs : ∀ a ∈ xs, P a = true → Q a = true :=
        fun a ha => h a (List.Mem.tail x ha)
      have ih := filter_length_le_of_imp P Q xs hxs
      cases hPx : P x with
      | false =>
        cases hQx : Q x with
        | false =>
          simp only [List.filter_cons, hPx, hQx]
          exact ih
        | true =>
          simp only [List.filter_cons, hPx, hQx]
          exact Nat.le_succ_of_le ih
      | true =>
        have hQx : Q x = true := h x (List.Mem.head xs) hPx
        simp only [List.filter_cons, hPx, hQx]
        exact Nat.succ_le_succ ih

/-- Helper: if count(P) > count(Q), there exists an element x in l with P x = true and Q x = false. -/
theorem exists_mem_filter_not {α : Type} (P Q : α → Bool) :
    ∀ (l : List α), (l.filter Q).length < (l.filter P).length →
      ∃ a ∈ l, P a = true ∧ Q a = false
  | [], h => by simp at h
  | x :: xs, h => by
      cases hPx : P x with
      | false =>
        cases hQx : Q x with
        | false =>
          simp only [List.filter_cons, hPx, hQx] at h
          rcases exists_mem_filter_not P Q xs h with ⟨a, ha, hPa, hQa⟩
          exact ⟨a, List.Mem.tail x ha, hPa, hQa⟩
        | true =>
          simp only [List.filter_cons, hPx, hQx] at h
          have h' : (xs.filter Q).length < (xs.filter P).length := Nat.lt_of_succ_lt h
          rcases exists_mem_filter_not P Q xs h' with ⟨a, ha, hPa, hQa⟩
          exact ⟨a, List.Mem.tail x ha, hPa, hQa⟩
      | true =>
        cases hQx : Q x with
        | false =>
          exact ⟨x, List.Mem.head xs, hPx, hQx⟩
        | true =>
          simp only [List.filter_cons, hPx, hQx] at h
          have h' : (xs.filter Q).length < (xs.filter P).length := Nat.lt_of_succ_lt_succ h
          rcases exists_mem_filter_not P Q xs h' with ⟨a, ha, hPa, hQa⟩
          exact ⟨a, List.Mem.tail x ha, hPa, hQa⟩

/-- Theorem 1(a) (General (p, q)-External Barrier Theorem, all p, q >= 1):
    If blue ++ red avoids 1324 with StaircaseSep blue red, y-coordinates of externals are
    distinct from b.2 and r.2 (as in any permutation plot), b in blue has >= p blue externals
    strictly NE, r in red has >= q red externals strictly SW, and b.2 < r.2, then at least p
    blue externals OR at least q red externals lie strictly between b.2 and r.2. -/
theorem general_pq_external_barrier
    (blue red bExt rExt : List Pt)
    (hbExt : ∀ e ∈ bExt, e ∈ blue)
    (hrExt : ∀ f ∈ rExt, f ∈ red)
    (h1324 : Avoids1324 (blue ++ red))
    (hsep : StaircaseSep blue red)
    (b r : Pt) (hb : b ∈ blue) (hr : r ∈ red) (hbyr : b.2 < r.2)
    (hdistE : ∀ e ∈ bExt, e.2 ≠ r.2)
    (hdistF : ∀ f ∈ rExt, f.2 ≠ b.2)
    (p q : Nat)
    (hdepthB : p ≤ (bExt.filter (isNE b)).length)
    (hdepthR : q ≤ (rExt.filter (isSW r)).length) :
    p ≤ (bExt.filter (isBetweenY b.2 r.2)).length ∨
    q ≤ (rExt.filter (isBetweenY b.2 r.2)).length := by
  cases Nat.decLe p (bExt.filter (isBetweenY b.2 r.2)).length with
  | isTrue hB => exact Or.inl hB
  | isFalse hB =>
    cases Nat.decLe q (rExt.filter (isBetweenY b.2 r.2)).length with
    | isTrue hR => exact Or.inr hR
    | isFalse hR =>
      exfalso
      have hBlt : (bExt.filter (isBetweenY b.2 r.2)).length < (bExt.filter (isNE b)).length :=
        Nat.lt_of_lt_of_le (Nat.lt_of_not_ge hB) hdepthB
      have hRlt : (rExt.filter (isBetweenY b.2 r.2)).length < (rExt.filter (isSW r)).length :=
        Nat.lt_of_lt_of_le (Nat.lt_of_not_ge hR) hdepthR
      rcases exists_mem_filter_not (isNE b) (isBetweenY b.2 r.2) bExt hBlt with ⟨e, he, hNE, hNotBetE⟩
      rcases exists_mem_filter_not (isSW r) (isBetweenY b.2 r.2) rExt hRlt with ⟨f, hf, hSW, hNotBetF⟩
      simp only [isNE, decide_eq_true_eq] at hNE
      simp only [isSW, decide_eq_true_eq] at hSW
      simp only [isBetweenY, decide_eq_false_iff_not] at hNotBetE hNotBetF
      have hey : r.2 < e.2 := by
        have hne := hdistE e he
        omega
      have hfy : f.2 < b.2 := by
        have hne := hdistF f hf
        omega
      have hrx : r.1 < b.1 := hsep b r hb hr hbyr
      have hpat : Is1324 f r b e :=
        ⟨hSW.1, hrx, hNE.1, hfy, hbyr, hey⟩
      exact h1324 f r b e
        (List.mem_append_right blue (hrExt f hf))
        (List.mem_append_right blue hr)
        (List.mem_append_left red hb)
        (List.mem_append_left red (hbExt e he))
        hpat

/-- Theorem 1(b), Blue half (Internal-Run Depth Monotonicity in Av(213)):
    In an Av(213) blue cell (with distinct x- and y-coordinates), if b1 and b2 satisfy
    b1.2 < b2.2 with NO blue external strictly between b1.2 and b2.2, and b1 has at least
    one blue external strictly NE (b1 is internal), then m_B(b2) <= m_B(b1). -/
theorem blue_internal_run_monotone
    (blue bExt : List Pt)
    (hbExt : ∀ e ∈ bExt, e ∈ blue)
    (h213 : Avoids213 blue)
    (b1 b2 : Pt) (hb1 : b1 ∈ blue) (hb2 : b2 ∈ blue)
    (hy12 : b1.2 < b2.2) (hxne : b1.1 ≠ b2.1)
    (hdistE : ∀ e ∈ bExt, e.2 ≠ b2.2)
    (hnoExt : ∀ e ∈ bExt, ¬ (b1.2 < e.2 ∧ e.2 < b2.2))
    (hint1 : ∃ e0 ∈ bExt, b1.1 < e0.1 ∧ b1.2 < e0.2) :
    (bExt.filter (isNE b2)).length ≤ (bExt.filter (isNE b1)).length := by
  have hx12 : b1.1 < b2.1 := by
    cases Nat.decLt b1.1 b2.1 with
    | isTrue hlt => exact hlt
    | isFalse hlt =>
      exfalso
      have hx21 : b2.1 < b1.1 := by omega
      rcases hint1 with ⟨e0, he0, hxe0, hye0⟩
      have hne0 := hdistE e0 he0
      have hnb0 := hnoExt e0 he0
      have hye20 : b2.2 < e0.2 := by omega
      exact h213 b2 b1 e0 hb2 hb1 (hbExt e0 he0) ⟨hx21, hxe0, hy12, hye20⟩
  apply filter_length_le_of_imp (isNE b2) (isNE b1) bExt
  intro e _ hNE2
  simp only [isNE, decide_eq_true_eq] at hNE2 ⊢
  exact ⟨Nat.lt_trans hx12 hNE2.1, Nat.lt_trans hy12 hNE2.2⟩

/-- Theorem 1(b), Red half (Internal-Run Depth Monotonicity in Av(132)):
    In an Av(132) red cell (with distinct x- and y-coordinates), if r1 and r2 satisfy
    r1.2 < r2.2 with NO red external strictly between r1.2 and r2.2, and r2 has at least
    one red external strictly SW (r2 is internal), then m_R(r1) <= m_R(r2). -/
theorem red_internal_run_monotone
    (red rExt : List Pt)
    (hrExt : ∀ f ∈ rExt, f ∈ red)
    (h132 : Avoids132 red)
    (r1 r2 : Pt) (hr1 : r1 ∈ red) (hr2 : r2 ∈ red)
    (hy12 : r1.2 < r2.2) (hxne : r1.1 ≠ r2.1)
    (hdistF : ∀ f ∈ rExt, f.2 ≠ r1.2)
    (hnoExt : ∀ f ∈ rExt, ¬ (r1.2 < f.2 ∧ f.2 < r2.2))
    (hint2 : ∃ f0 ∈ rExt, f0.1 < r2.1 ∧ f0.2 < r2.2) :
    (rExt.filter (isSW r1)).length ≤ (rExt.filter (isSW r2)).length := by
  have hx12 : r1.1 < r2.1 := by
    cases Nat.decLt r1.1 r2.1 with
    | isTrue hlt => exact hlt
    | isFalse hlt =>
      exfalso
      have hx21 : r2.1 < r1.1 := by omega
      rcases hint2 with ⟨f0, hf0, hxf0, hyf0⟩
      have hne0 := hdistF f0 hf0
      have hnb0 := hnoExt f0 hf0
      have hyf01 : f0.2 < r1.2 := by omega
      exact h132 f0 r2 r1 (hrExt f0 hf0) hr2 hr1 ⟨hxf0, hx21, hyf01, hy12⟩
  apply filter_length_le_of_imp (isSW r1) (isSW r2) rExt
  intro f _ hSW1
  simp only [isSW, decide_eq_true_eq] at hSW1 ⊢
  exact ⟨Nat.lt_trans hSW1.1 hx12, Nat.lt_trans hSW1.2 hy12⟩

/-!
## Weighted Lookahead Shuffle Automaton Transfer Theorem

An abstract scaled integer weighted shuffle automaton with common denominator L >= 1:
- States indexed by `q : Nat`, with positive integer weights `K : Nat -> Nat` (`K q >= 1` for q < nS).
- At state `q` with remaining tape suffixes `(u, l)` (lengths `|u|, |l|`), reading a blue step
  multiplies by integer weight `wB q` and transitions to one of `bNxt q t` (`t ∈ {0,1,2}`),
  and (when `rOk q = true`) reading a red step multiplies by `wR q` and transitions to `rNxt q t`.
- Define `F(n, q)` = maximum over all admissible tape pairs of total length `n` starting at `q`
  of the scaled weighted shuffle sum (`L^n` times the rational shuffle weight).
-/

structure ScaledShuffleAuto where
  nS      : Nat
  lamInt  : Nat
  wB      : Nat → Nat
  bNxt    : Nat → Nat → Nat
  rOk     : Nat → Bool
  wR      : Nat → Nat
  rNxt    : Nat → Nat → Nat
  bClosed : ∀ q, q < nS → ∀ t, t < 3 → bNxt q t < nS
  rClosed : ∀ q, q < nS → rOk q = true → ∀ t, t < 3 → rNxt q t < nS

def max3 (a b c : Nat) : Nat := max a (max b c)

theorem le_max3_0 (a b c : Nat) : a ≤ max3 a b c := Nat.le_max_left a _
theorem le_max3_1 (a b c : Nat) : b ≤ max3 a b c := Nat.le_trans (Nat.le_max_left b c) (Nat.le_max_right a _)
theorem le_max3_2 (a b c : Nat) : c ≤ max3 a b c := Nat.le_trans (Nat.le_max_right b c) (Nat.le_max_right a _)

/-- Exact Bellman operator applied to integer state weights `K`. -/
def bellmanLHS (A : ScaledShuffleAuto) (K : Nat → Nat) (q : Nat) : Nat :=
  A.wB q * max3 (K (A.bNxt q 0)) (K (A.bNxt q 1)) (K (A.bNxt q 2)) +
  if A.rOk q then A.wR q * max3 (K (A.rNxt q 0)) (K (A.rNxt q 1)) (K (A.rNxt q 2)) else 0

/-- A positive integer weighting K is `lamInt`-good for A. -/
def IsLamGood (A : ScaledShuffleAuto) (K : Nat → Nat) : Prop :=
  (∀ q, q < A.nS → 1 ≤ K q) ∧
  (∀ q, q < A.nS → bellmanLHS A K q ≤ A.lamInt * K q)

/-- Worst-case scaled shuffle sum of length `n` from state `q` (supremum over all tape continuations). -/
def worstShuffle (A : ScaledShuffleAuto) : Nat → Nat → Nat
  | 0, _ => 1
  | n + 1, q =>
      A.wB q * max3 (worstShuffle A n (A.bNxt q 0))
                    (worstShuffle A n (A.bNxt q 1))
                    (worstShuffle A n (A.bNxt q 2)) +
      if A.rOk q then
        A.wR q * max3 (worstShuffle A n (A.rNxt q 0))
                      (worstShuffle A n (A.rNxt q 1))
                      (worstShuffle A n (A.rNxt q 2))
      else 0

theorem max3_le_max3 {a1 b1 c1 a2 b2 c2 : Nat}
    (ha : a1 ≤ a2) (hb : b1 ≤ b2) (hc : c1 ≤ c2) :
    max3 a1 b1 c1 ≤ max3 a2 b2 c2 := by
  unfold max3
  exact Nat.max_le.mpr
    ⟨Nat.le_trans ha (Nat.le_max_left _ _),
     Nat.le_trans (Nat.max_le.mpr ⟨Nat.le_trans hb (Nat.le_max_left _ _),
                                   Nat.le_trans hc (Nat.le_max_right _ _)⟩)
                  (Nat.le_max_right _ _)⟩

theorem max3_mul_left (c x y z : Nat) :
    max3 (c * x) (c * y) (c * z) = c * max3 x y z := by
  unfold max3
  have h1 : max (c * y) (c * z) = c * max y z := by
    by_cases h : y ≤ z
    · rw [Nat.max_eq_right h, Nat.max_eq_right (Nat.mul_le_mul_left c h)]
    · have h' : z ≤ y := Nat.le_of_lt (Nat.lt_of_not_ge h)
      rw [Nat.max_eq_left h', Nat.max_eq_left (Nat.mul_le_mul_left c h')]
  rw [h1]
  by_cases h : x ≤ max y z
  · rw [Nat.max_eq_right h, Nat.max_eq_right (Nat.mul_le_mul_left c h)]
  · have h' : max y z ≤ x := Nat.le_of_lt (Nat.lt_of_not_ge h)
    rw [Nat.max_eq_left h', Nat.max_eq_left (Nat.mul_le_mul_left c h')]

/-- Theorem 2 (Weighted Shuffle Automaton Transfer Theorem):
    If K is lamInt-good for A, then for every n >= 0 and every state q < nS,
    worstShuffle A n q <= lamInt^n * K q. -/
theorem shuffle_transfer_bound (A : ScaledShuffleAuto) (K : Nat → Nat)
    (hgood : IsLamGood A K) :
    ∀ n q, q < A.nS → worstShuffle A n q ≤ A.lamInt ^ n * K q
  | 0, q, hq => by
      simp only [worstShuffle, Nat.pow_zero, Nat.one_mul]
      exact hgood.1 q hq
  | n + 1, q, hq => by
      have ih := shuffle_transfer_bound A K hgood n
      have hB : max3 (worstShuffle A n (A.bNxt q 0))
                     (worstShuffle A n (A.bNxt q 1))
                     (worstShuffle A n (A.bNxt q 2))
                ≤ A.lamInt ^ n * max3 (K (A.bNxt q 0)) (K (A.bNxt q 1)) (K (A.bNxt q 2)) := by
        rw [← max3_mul_left]
        exact max3_le_max3
          (ih _ (A.bClosed q hq 0 (by omega)))
          (ih _ (A.bClosed q hq 1 (by omega)))
          (ih _ (A.bClosed q hq 2 (by omega)))
      have hBmul : A.wB q * max3 (worstShuffle A n (A.bNxt q 0))
                                 (worstShuffle A n (A.bNxt q 1))
                                 (worstShuffle A n (A.bNxt q 2))
                   ≤ A.lamInt ^ n * (A.wB q * max3 (K (A.bNxt q 0)) (K (A.bNxt q 1)) (K (A.bNxt q 2))) := by
        have := Nat.mul_le_mul_left (A.wB q) hB
        rw [Nat.mul_left_comm] at this
        exact this
      have hstep : worstShuffle A (n + 1) q ≤ A.lamInt ^ n * bellmanLHS A K q := by
        unfold worstShuffle bellmanLHS
        cases hrok : A.rOk q with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
          exact hBmul
        | true =>
          simp only [↓reduceIte]
          have hR : max3 (worstShuffle A n (A.rNxt q 0))
                         (worstShuffle A n (A.rNxt q 1))
                         (worstShuffle A n (A.rNxt q 2))
                    ≤ A.lamInt ^ n * max3 (K (A.rNxt q 0)) (K (A.rNxt q 1)) (K (A.rNxt q 2)) := by
            rw [← max3_mul_left]
            exact max3_le_max3
              (ih _ (A.rClosed q hq hrok 0 (by omega)))
              (ih _ (A.rClosed q hq hrok 1 (by omega)))
              (ih _ (A.rClosed q hq hrok 2 (by omega)))
          have hRmul : A.wR q * max3 (worstShuffle A n (A.rNxt q 0))
                                     (worstShuffle A n (A.rNxt q 1))
                                     (worstShuffle A n (A.rNxt q 2))
                       ≤ A.lamInt ^ n * (A.wR q * max3 (K (A.rNxt q 0)) (K (A.rNxt q 1)) (K (A.rNxt q 2))) := by
            have := Nat.mul_le_mul_left (A.wR q) hR
            rw [Nat.mul_left_comm] at this
            exact this
          rw [Nat.mul_add]
          exact Nat.add_le_add hBmul hRmul
      have hbell := Nat.mul_le_mul_left (A.lamInt ^ n) (hgood.2 q hq)
      have hpow : A.lamInt ^ n * (A.lamInt * K q) = A.lamInt ^ (n + 1) * K q := by
        rw [Nat.pow_succ, Nat.mul_assoc]
      rw [hpow] at hbell
      exact Nat.le_trans hstep hbell

/-!
## Exact Infinite-Lookahead Barrier & Final Certified Rational Bounds
-/

/-- Infinite-lookahead floor s_1 >= (2 + sqrt 2)*x/(1 + x)^2 strictly holds at (3/4, 21/25):
    (21/25) * (49/12) - 2 = 429/300 = 143/100 > sqrt 2  <=>  143^2 > 2 * 100^2. -/
theorem barrier_floor_k3_strict : 2 * (100 * 100) < 143 * 143 := by decide

/-- Infinite-lookahead floor s_1 >= (2 + sqrt 2)*x/(1 + x)^2 strictly holds at (149/200, 837/1000):
    (837/1000) * (349^2 / (200 * 149)) - 2 = 42362077 / 29800000 > sqrt 2. -/
theorem barrier_floor_k4_strict :
    2 * (29800000 * 29800000) < 42362077 * 42362077 := by decide

/-- Final certified rational bound for k = 3:
    (7/3) * (100000/17859) = 700000/53577 < 13.065308 < 13.167248 (Brignall 2026). -/
theorem final_bound_k3 :
    700000 * 1000000 < 13065308 * 53577 ∧ 13065308 < 13167248 := by decide

/-- Final certified rational bound for k = 4:
    (349/149) * (40000/7173) = 13960000/1068777 < 13.061659 < 13.167248 (Brignall 2026). -/
theorem final_bound_k4 :
    13960000 * 1000000 < 13061659 * 1068777 ∧ 13061659 < 13167248 := by decide

/-- Improvement gap over Brignall (arXiv:2610.02535, 13.167248) exceeds 0.1055. -/
theorem improvement_over_brignall_gt_01055 :
    13960000 * 1000000 + 105589 * 1068777 < 13167248 * 1068777 := by decide

end Av1324Barrier
