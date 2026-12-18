import Mathlib

/-!
# Doubling lower bound for degrees of ordered 2x2-indicator counts (Theorem 2 of PROOFS.md)

A row of width `w` is a binary word of length `w + 1`, ordered lexicographically (first entry most
significant; Mathlib's `Pi.Lex` order on `Lex (Fin (w+1) → Bool)`). A chain is a strictly increasing
list of rows; it is admissible if, for each pair of adjacent columns `j, j+1`, the first row where the
two columns differ has a `0` in column `j` and a `1` in column `j+1` (columns lexicographically
nondecreasing). For a predicate `P` on 2x2 blocks, `label P r s : Fin w → Bool` marks the blocks of
rows `r` over `s` satisfying `P`; step `r → s` of a chain is a break unless
`label r r = label r s = label s s`. `D P w` is the maximal number of breaks of an admissible chain.
-/

namespace IndicatorDegrees

/-- A row of width `w`: a binary word of length `w + 1`. -/
abbrev Row (w : ℕ) := Fin (w + 1) → Bool

/-- Strict lexicographic order on rows, the first entry being the most significant. -/
def RowLt {w : ℕ} (r s : Row w) : Prop := toLex r < toLex s

/-- Which of the `w` 2x2 blocks formed by row `r` on top of row `s` satisfy `P`. -/
def label (P : Bool → Bool → Bool → Bool → Bool) {w : ℕ} (r s : Row w) : Fin w → Bool :=
  fun j => P (r j.castSucc) (r j.succ) (s j.castSucc) (s j.succ)

/-- Step `r → s` is a break unless `label r r = label r s = label s s`. -/
def IsBreak (P : Bool → Bool → Bool → Bool → Bool) {w : ℕ} (r s : Row w) : Prop :=
  ¬ (label P r r = label P r s ∧ label P r s = label P s s)

/-- Two columns, given as the list of their entry pairs, are in lexicographically nondecreasing
order: at the first pair of unequal entries the left one is `0` and the right one is `1`. -/
def ColLe : List (Bool × Bool) → Prop
  | [] => True
  | (a, b) :: t => (a = false ∧ b = true) ∨ (a = b ∧ ColLe t)

/-- A chain of rows is admissible: strictly increasing, with lexicographically nondecreasing columns. -/
def Admissible {w : ℕ} (C : List (Row w)) : Prop :=
  C.IsChain RowLt ∧ ∀ j : Fin w, ColLe (C.map fun r => (r j.castSucc, r j.succ))

instance {w : ℕ} (P : Bool → Bool → Bool → Bool → Bool) (r s : Row w) :
    Decidable (IsBreak P r s) := by
  unfold IsBreak; infer_instance

/-- Number of breaks of a chain. -/
def breaks (P : Bool → Bool → Bool → Bool → Bool) {w : ℕ} : List (Row w) → ℕ
  | r :: s :: t => (if IsBreak P r s then 1 else 0) + breaks P (s :: t)
  | _ => 0

/-- The maximal number of breaks over admissible chains of width `w`. -/
noncomputable def D (P : Bool → Bool → Bool → Bool → Bool) (w : ℕ) : ℕ :=
  sSup {n | ∃ C : List (Row w), Admissible C ∧ breaks P C = n}

variable (P : Bool → Bool → Bool → Bool → Bool)

/-- Prefix a row with one bit. -/
def pre {w : ℕ} (b : Bool) (r : Row w) : Row (w + 1) := Fin.cons b r

@[simp] lemma pre_zero {w : ℕ} (b : Bool) (r : Row w) : pre b r 0 = b := rfl
@[simp] lemma pre_succ {w : ℕ} (b : Bool) (r : Row w) (i : Fin (w + 1)) : pre b r i.succ = r i := rfl

lemma rowLt_cons_cons {w : ℕ} (a b : Bool) (r s : Row w) :
    RowLt (pre a r) (pre b s) ↔ a < b ∨ a = b ∧ RowLt r s :=
  Fin.pi_lex_lt_cons_cons (s := fun {_} (x y : Bool) => x < y)

lemma breaks_le_breaks_cons {w : ℕ} (a : Row w) (l : List (Row w)) :
    breaks P l ≤ breaks P (a :: l) := by
  cases l with
  | nil => simp [breaks]
  | cons s t => simp only [breaks]; omega

lemma breaks_append {w : ℕ} (l₁ l₂ : List (Row w)) :
    breaks P l₁ + breaks P l₂ ≤ breaks P (l₁ ++ l₂) := by
  induction l₁ with
  | nil => simp [breaks]
  | cons a t ih =>
    cases t with
    | nil => simpa [breaks] using breaks_le_breaks_cons P a l₂
    | cons b t' =>
      simp only [List.cons_append, breaks] at ih ⊢
      omega

lemma isBreak_cons {w : ℕ} (b : Bool) (r s : Row w) (h : IsBreak P r s) :
    IsBreak P (pre b r) (pre b s) := by
  intro ⟨h1, h2⟩
  apply h
  constructor <;> funext j
  · have := congrFun h1 j.succ
    simpa only [label, ← Fin.succ_castSucc, pre_succ] using this
  · have := congrFun h2 j.succ
    simpa only [label, ← Fin.succ_castSucc, pre_succ] using this

lemma breaks_map_cons {w : ℕ} (b : Bool) (C : List (Row w)) :
    breaks P C ≤ breaks P (C.map (pre b)) := by
  induction C with
  | nil => simp [breaks]
  | cons r t ih =>
    cases t with
    | nil => simp [breaks]
    | cons s t' =>
      simp only [List.map_cons, breaks] at ih ⊢
      have : (if IsBreak P r s then 1 else 0) ≤
          (if IsBreak P (pre b r) (pre b s) then 1 else 0) := by
        by_cases hb : IsBreak P r s
        · simp [hb, isBreak_cons P b r s hb]
        · simp [hb]
      omega

lemma colLe_append {l m : List (Bool × Bool)} (hl : ColLe l) (hm : ColLe m) : ColLe (l ++ m) := by
  induction l with
  | nil => simpa using hm
  | cons p t ih =>
    obtain ⟨a, b⟩ := p
    rcases hl with h | ⟨h1, h2⟩
    · exact Or.inl h
    · exact Or.inr ⟨h1, ih h2⟩

lemma colLe_of_exists {l : List (Bool × Bool)} (m : List (Bool × Bool))
    (hex : ∃ p ∈ l, p.2 = true) (hall : ∀ p ∈ l, p.1 = false) : ColLe (l ++ m) := by
  induction l with
  | nil => simp at hex
  | cons p t ih =>
    obtain ⟨a, b⟩ := p
    have ha : a = false := hall (a, b) (by simp)
    cases b with
    | true => exact Or.inl ⟨ha, rfl⟩
    | false =>
      refine Or.inr ⟨ha, ih ?_ (fun q hq => hall q (List.mem_cons_of_mem _ hq))⟩
      obtain ⟨q, hq, hq2⟩ := hex
      rcases List.mem_cons.mp hq with rfl | hq
      · simp at hq2
      · exact ⟨q, hq, hq2⟩

/-- Every admissible chain can be extended, without losing breaks, to one containing a row
whose first entry is `1` (append the all-ones row if needed). -/
lemma exists_row_one {w : ℕ} (C : List (Row w)) (hC : Admissible C) :
    ∃ C' : List (Row w), Admissible C' ∧ breaks P C ≤ breaks P C' ∧ ∃ r ∈ C', r 0 = true := by
  by_cases h : ∃ r ∈ C, r 0 = true
  · exact ⟨C, hC, le_rfl, h⟩
  push Not at h
  refine ⟨C ++ [fun _ => true], ⟨?_, fun j => ?_⟩, ?_, ⟨fun _ => true, by simp, rfl⟩⟩
  · rw [List.isChain_append]
    refine ⟨hC.1, List.isChain_singleton _, fun x hx y hy => ?_⟩
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
    subst hy
    have hxC : x ∈ C := List.mem_of_mem_getLast? hx
    have hx0 : x 0 = false := by simpa using h x hxC
    show Pi.Lex (· < ·) (· < ·) x (fun _ => true)
    exact ⟨0, fun j hj => absurd hj (Fin.not_lt_zero j), by simp [hx0]⟩
  · rw [List.map_append]
    exact colLe_append (hC.2 j) (Or.inr ⟨rfl, trivial⟩)
  · have := breaks_append P C [fun _ => true]
    simp only [breaks] at this
    omega

/-- Chain-level form of Theorem 2: an admissible chain of width `w` with `B` breaks yields an
admissible chain of width `w + 1` with at least `2 B` breaks. -/
theorem exists_double {w : ℕ} (C : List (Row w)) (hC : Admissible C) :
    ∃ C₂ : List (Row (w + 1)), Admissible C₂ ∧ 2 * breaks P C ≤ breaks P C₂ := by
  obtain ⟨C', hC', hbr, r₁, hr₁, hr₁0⟩ := exists_row_one P C hC
  refine ⟨C'.map (pre false) ++ C'.map (pre true), ⟨?_, fun j => ?_⟩, ?_⟩
  · rw [List.isChain_append, List.isChain_map, List.isChain_map]
    refine ⟨hC'.1.imp fun r s h => (rowLt_cons_cons _ _ _ _).2 (Or.inr ⟨rfl, h⟩),
      hC'.1.imp fun r s h => (rowLt_cons_cons _ _ _ _).2 (Or.inr ⟨rfl, h⟩), ?_⟩
    intro x hx y hy
    rw [List.getLast?_map, Option.mem_map] at hx
    rw [List.head?_map, Option.mem_map] at hy
    obtain ⟨x', -, rfl⟩ := hx
    obtain ⟨y', -, rfl⟩ := hy
    exact (rowLt_cons_cons _ _ _ _).2 (Or.inl (by decide))
  · refine Fin.cases ?_ (fun k => ?_) j
    · simp only [List.map_append, List.map_map, Function.comp_def, Fin.castSucc_zero,
        pre_zero, pre_succ]
      exact colLe_of_exists _ ⟨(false, r₁ 0), List.mem_map.2 ⟨r₁, hr₁, rfl⟩, hr₁0⟩
        (fun p hp => by obtain ⟨q, -, rfl⟩ := List.mem_map.1 hp; rfl)
    · simp only [List.map_append, List.map_map, Function.comp_def, ← Fin.succ_castSucc,
        pre_succ]
      exact colLe_append (hC'.2 k) (hC'.2 k)
  · have h1 := breaks_append P (C'.map (pre false)) (C'.map (pre true))
    have h2 := breaks_map_cons P false C'
    have h3 := breaks_map_cons P true C'
    omega

lemma breaks_le_length {w : ℕ} (C : List (Row w)) : breaks P C ≤ C.length := by
  induction C with
  | nil => simp [breaks]
  | cons r t ih =>
    cases t with
    | nil => simp [breaks]
    | cons s t' =>
      simp only [breaks, List.length_cons] at ih ⊢
      split_ifs <;> omega

lemma breaks_le_card {w : ℕ} (C : List (Row w)) (hC : Admissible C) :
    breaks P C ≤ Fintype.card (Row w) := by
  have : Trans (@RowLt w) RowLt RowLt := ⟨fun h1 h2 => lt_trans h1 h2⟩
  have hpw : C.Pairwise RowLt := List.isChain_iff_pairwise.1 hC.1
  have hnd : C.Nodup :=
    hpw.imp fun {a b} (h : RowLt a b) (e : a = b) => by subst e; exact lt_irrefl _ h
  exact (breaks_le_length P C).trans hnd.length_le_card

/-- **Theorem 2.** `D P (w + 1) ≥ 2 * D P w` for every predicate `P` and width `w`. -/
theorem two_mul_D_le (w : ℕ) : 2 * D P w ≤ D P (w + 1) := by
  have hbdd : ∀ v, BddAbove {n | ∃ C : List (Row v), Admissible C ∧ breaks P C = n} :=
    fun v => ⟨Fintype.card (Row v), by rintro _ ⟨C, hC, rfl⟩; exact breaks_le_card P C hC⟩
  have hne : {n | ∃ C : List (Row w), Admissible C ∧ breaks P C = n}.Nonempty :=
    ⟨0, [], ⟨List.isChain_nil, fun _ => trivial⟩, by simp [breaks]⟩
  obtain ⟨C, hC, hCD⟩ := Nat.sSup_mem hne (hbdd w)
  obtain ⟨C₂, hC₂, hle⟩ := exists_double P C hC
  have : breaks P C₂ ≤ D P (w + 1) := le_csSup (hbdd (w + 1)) ⟨C₂, hC₂, rfl⟩
  have e : breaks P C = D P w := hCD
  omega

/-! ## Theorem 1: `a P w n = Θ(n ^ D P w)` -/

/-- Non-strict lexicographic order on rows. -/
def RowLe {w : ℕ} (r s : Row w) : Prop := toLex r ≤ toLex s

/-- An input: a list of rows (the rows of a binary matrix with `w + 1` columns) whose rows are
lexicographically nondecreasing and whose columns are lexicographically nondecreasing. -/
def IsInput {w : ℕ} (l : List (Row w)) : Prop :=
  l.IsChain RowLe ∧ ∀ j : Fin w, ColLe (l.map fun r => (r j.castSucc, r j.succ))

/-- The output: the rows of the indicator array, one per pair of consecutive input rows. -/
def out {w : ℕ} : List (Row w) → List (Fin w → Bool)
  | r :: s :: t => label P r s :: out (s :: t)
  | _ => []

/-- Hardin's count: the number of distinct `n x w` indicator arrays coming from
`(n+1) x (w+1)` binary matrices with lexicographically nondecreasing rows and columns. -/
noncomputable def a (w n : ℕ) : ℕ :=
  {o | ∃ l : List (Row w), l.length = n + 1 ∧ IsInput l ∧ out P l = o}.ncard

lemma colLe_cons (p : Bool × Bool) (t : List (Bool × Bool)) :
    ColLe (p :: t) ↔ (p.1 = false ∧ p.2 = true) ∨ (p.1 = p.2 ∧ ColLe t) := by
  obtain ⟨x, y⟩ := p; rfl

/-- `Dd l C`: `C` is `l` with consecutive repetitions removed. -/
inductive Dd {α : Type} : List α → List α → Prop
  | single (r : α) : Dd [r] [r]
  | dup (r : α) (l C : List α) : Dd (r :: l) C → Dd (r :: r :: l) C
  | keep (r s : α) (l C : List α) : r ≠ s → Dd (s :: l) (s :: C) → Dd (r :: s :: l) (r :: s :: C)

lemma Dd.exists {α : Type} [DecidableEq α] (l : List α) (r : α) : ∃ C, Dd (r :: l) (r :: C) := by
  induction l generalizing r with
  | nil => exact ⟨[], Dd.single r⟩
  | cons s l ih =>
    obtain ⟨C, hC⟩ := ih s
    by_cases h : r = s
    · subst h; exact ⟨C, Dd.dup _ _ _ hC⟩
    · exact ⟨s :: C, Dd.keep _ _ _ _ h hC⟩

lemma Dd.colLe {α : Type} {l C : List α} (h : Dd l C) (f : α → Bool × Bool) :
    ColLe (l.map f) → ColLe (C.map f) := by
  induction h with
  | single r => exact id
  | dup r l C _ ih =>
    intro hl
    simp only [List.map_cons, colLe_cons] at hl ih
    rcases hl with h | ⟨_, h⟩
    · exact ih (Or.inl h)
    · exact ih h
  | keep r s l C _ _ ih =>
    intro hl
    simp only [List.map_cons, colLe_cons] at hl ih ⊢
    rcases hl with h | ⟨e, h⟩
    · exact Or.inl h
    · exact Or.inr ⟨e, ih h⟩

lemma Dd.colLe_rev {α : Type} {l C : List α} (h : Dd l C) (f : α → Bool × Bool) :
    ColLe (C.map f) → ColLe (l.map f) := by
  induction h with
  | single r => exact id
  | dup r l C _ ih =>
    intro hC
    have h1 := ih hC
    simp only [List.map_cons, colLe_cons] at h1 ⊢
    rcases h1 with h | ⟨e, _⟩
    · exact Or.inl h
    · exact Or.inr ⟨e, (colLe_cons _ _).1 (by simpa using ih hC) |>.elim Or.inl Or.inr⟩
  | keep r s l C _ _ ih =>
    intro hC
    simp only [List.map_cons, colLe_cons] at hC ih ⊢
    rcases hC with h | ⟨e, h⟩
    · exact Or.inl h
    · exact Or.inr ⟨e, ih h⟩

lemma Dd.chain {w : ℕ} {l C : List (Row w)} (h : Dd l C) :
    l.IsChain RowLe → C.IsChain RowLt := by
  induction h with
  | single r => exact fun _ => List.isChain_singleton r
  | dup r l C _ ih => intro hl; exact ih (List.isChain_cons_cons.1 hl).2
  | keep r s l C hrs _ ih =>
    intro hl
    obtain ⟨hle, hl'⟩ := List.isChain_cons_cons.1 hl
    exact List.isChain_cons_cons.2
      ⟨lt_of_le_of_ne hle (fun e => hrs (toLex.injective e)), ih hl'⟩

lemma Dd.chain_rev {w : ℕ} {l C : List (Row w)} (h : Dd l C) :
    C.IsChain RowLt → l.IsChain RowLe := by
  induction h with
  | single r => exact fun _ => List.isChain_singleton r
  | dup r l C _ ih =>
    intro hC
    have := ih hC
    exact List.isChain_cons_cons.2 ⟨le_refl (toLex r), this⟩
  | keep r s l C _ _ ih =>
    intro hC
    obtain ⟨hlt, hC'⟩ := List.isChain_cons_cons.1 hC
    exact List.isChain_cons_cons.2 ⟨le_of_lt hlt, ih hC'⟩

lemma Dd.admissible {w : ℕ} {l C : List (Row w)} (h : Dd l C) (hl : IsInput l) : Admissible C :=
  ⟨h.chain hl.1, fun j => h.colLe _ (hl.2 j)⟩

/-- Words made of `B + 1` constant blocks separated by `B` single letters; `g` is the letter of
the first block. -/
inductive FormH {L : Type} : L → ℕ → List L → Prop
  | base (g : L) (x : ℕ) : FormH g 0 (List.replicate x g)
  | brk (g : L) (x : ℕ) (T g' : L) (B : ℕ) (u : List L) :
      FormH g' B u → FormH g (B + 1) (List.replicate x g ++ T :: u)

lemma FormH.cons {L : Type} {g : L} {B : ℕ} {u : List L} (h : FormH g B u) : FormH g B (g :: u) := by
  cases h with
  | base _ x => simpa [List.replicate_succ] using FormH.base g (x + 1)
  | brk _ x T g' B u h => simpa [List.replicate_succ] using FormH.brk g (x + 1) T g' B u h

lemma Dd.formH {w : ℕ} {l C : List (Row w)} (h : Dd l C) :
    ∀ r ∈ l.head?, FormH (label P r r) (breaks P C) (out P l) := by
  induction h with
  | single r =>
    intro r' hr
    obtain rfl : r = r' := by simpa using hr
    simpa [out, breaks] using FormH.base (label P r r) 0
  | dup r l C _ ih =>
    intro r' hr
    obtain rfl : r = r' := by simpa using hr
    simpa [out] using (ih r rfl).cons
  | keep r s l C _ _ ih =>
    intro r' hr
    obtain rfl : r = r' := by simpa using hr
    have hs := ih s rfl
    simp only [out, breaks]
    by_cases hb : IsBreak P r s
    · rw [if_pos hb, add_comm]
      simpa using FormH.brk (label P r r) 0 (label P r s) (label P s s) _ _ hs
    · rw [if_neg hb, zero_add]
      unfold IsBreak at hb; push Not at hb
      obtain ⟨h1, h2⟩ := hb
      rw [← h1]
      rw [← h2, ← h1] at hs
      exact hs.cons

lemma out_length {w : ℕ} (l : List (Row w)) : (out P l).length = l.length - 1 := by
  induction l with
  | nil => rfl
  | cons r t ih =>
    cases t with
    | nil => rfl
    | cons s t' => simp only [out, List.length_cons] at ih ⊢; omega

lemma breaks_le_D {w : ℕ} (C : List (Row w)) (hC : Admissible C) : breaks P C ≤ D P w :=
  le_csSup ⟨Fintype.card (Row w), by rintro _ ⟨C, hC, rfl⟩; exact breaks_le_card P C hC⟩
    ⟨C, hC, rfl⟩

/-- Words of length `n` of the block form with `B` separators. -/
def FF {L : Type} (B n : ℕ) : Set (List L) := {u | u.length = n ∧ ∃ g, FormH g B u}

lemma FF_ncard {L : Type} [Fintype L] (B n : ℕ) :
    (FF (L := L) B n).ncard ≤ Fintype.card L ^ (2 * B + 1) * (n + 1) ^ B := by
  induction B generalizing n with
  | zero =>
    have hsub : FF (L := L) 0 n ⊆ Set.range (fun g : L => List.replicate n g) := by
      rintro u ⟨hu, g, hg⟩
      cases hg with
      | base _ x => exact ⟨g, by simp at hu; simp [hu]⟩
    calc (FF (L := L) 0 n).ncard ≤ (Set.range (fun g : L => List.replicate n g)).ncard :=
          Set.ncard_le_ncard hsub (Set.finite_range _)
      _ ≤ Fintype.card L := by
          rw [← Set.image_univ]
          exact (Set.ncard_image_le Set.finite_univ).trans (by simp [Set.ncard_univ])
      _ = _ := by simp
  | succ B ih =>
    let S : Fin n × L × L → Set (List L) := fun p =>
      (fun u => List.replicate p.1 p.2.1 ++ p.2.2 :: u) '' FF B (n - p.1 - 1)
    have hsub : FF (L := L) (B + 1) n ⊆ ⋃ p, S p := by
      rintro u ⟨hu, g, hg⟩
      cases hg with
      | brk _ x T g' B' u' h' =>
        simp only [List.length_append, List.length_replicate, List.length_cons] at hu
        refine Set.mem_iUnion.2 ⟨(⟨x, by omega⟩, g, T), u', ⟨by simp; omega, g', h'⟩, rfl⟩
    have hfin : (⋃ p, S p).Finite := Set.finite_iUnion fun p =>
      ((List.finite_length_eq L _).subset fun u hu => hu.1).image _
    calc (FF (L := L) (B + 1) n).ncard ≤ (⋃ p, S p).ncard := Set.ncard_le_ncard hsub hfin
      _ ≤ ∑ p, (S p).ncard := Set.ncard_iUnion_le_of_fintype S
      _ ≤ ∑ _p : Fin n × L × L, Fintype.card L ^ (2 * B + 1) * (n + 1) ^ B := by
          refine Finset.sum_le_sum fun p _ => ?_
          refine (Set.ncard_image_le ((List.finite_length_eq L _).subset fun u hu => hu.1)).trans ?_
          refine (ih _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
      _ = n * Fintype.card L ^ 2 * (Fintype.card L ^ (2 * B + 1) * (n + 1) ^ B) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
            smul_eq_mul]; ring
      _ ≤ Fintype.card L ^ (2 * (B + 1) + 1) * (n + 1) ^ (B + 1) := by
          have : n ≤ n + 1 := by omega
          calc n * Fintype.card L ^ 2 * (Fintype.card L ^ (2 * B + 1) * (n + 1) ^ B)
              = n * (Fintype.card L ^ (2 * (B + 1) + 1) * (n + 1) ^ B) := by ring
            _ ≤ (n + 1) * (Fintype.card L ^ (2 * (B + 1) + 1) * (n + 1) ^ B) :=
                Nat.mul_le_mul_right _ this
            _ = _ := by ring

/-- Upper bound of Theorem 1. -/
theorem a_le (w n : ℕ) :
    a P w n ≤ (D P w + 1) * Fintype.card (Fin w → Bool) ^ (2 * D P w + 1) * (n + 1) ^ D P w := by
  set K := Fintype.card (Fin w → Bool)
  have hsub : {o | ∃ l : List (Row w), l.length = n + 1 ∧ IsInput l ∧ out P l = o} ⊆
      ⋃ B : Fin (D P w + 1), FF (L := Fin w → Bool) B n := by
    rintro o ⟨l, hl, hin, rfl⟩
    obtain ⟨r, l', rfl⟩ : ∃ r l', l = r :: l' := by
      cases l with
      | nil => simp at hl
      | cons r l' => exact ⟨r, l', rfl⟩
    obtain ⟨C, hC⟩ := Dd.exists l' r
    have hB := breaks_le_D P _ (hC.admissible hin)
    refine Set.mem_iUnion.2 ⟨⟨breaks P (r :: C), by omega⟩, ?_, _, hC.formH P r rfl⟩
    rw [out_length]; simpa using hl
  have hfin : (⋃ B : Fin (D P w + 1), FF (L := Fin w → Bool) B n).Finite :=
    Set.finite_iUnion fun _ => (List.finite_length_eq _ n).subset fun u hu => hu.1
  calc a P w n ≤ (⋃ B : Fin (D P w + 1), FF (L := Fin w → Bool) B n).ncard :=
        Set.ncard_le_ncard hsub hfin
    _ ≤ ∑ B : Fin (D P w + 1), (FF (L := Fin w → Bool) B n).ncard :=
        Set.ncard_iUnion_le_of_fintype _
    _ ≤ ∑ _B : Fin (D P w + 1), K ^ (2 * D P w + 1) * (n + 1) ^ D P w := by
        refine Finset.sum_le_sum fun B _ => (FF_ncard _ _).trans ?_
        have hK : 1 ≤ K := Fintype.card_pos
        exact Nat.mul_le_mul (Nat.pow_le_pow_right hK (by omega))
          (Nat.pow_le_pow_right (by omega) (by omega))
    _ = _ := by simp [Finset.sum_const]; ring

/-! ### Lower bound -/

/-- The input with rows `C` repeated `Ls` times. -/
def inp {w : ℕ} : List (Row w) → List ℕ → List (Row w)
  | r :: C, L :: Ls => List.replicate L r ++ inp C Ls
  | _, _ => []

/-- Prefix sums of the multiplicities at the break steps. -/
def bps {w : ℕ} : List (Row w) → List ℕ → List ℕ
  | r :: s :: C, L :: Ls =>
      (if IsBreak P r s then [L] else []) ++ (bps (s :: C) Ls).map (L + ·)
  | _, _ => []

/-- Multiplicities: `2 + y_m` at the source of the `m`-th break, `2` at other non-final rows,
`z` at the final row. -/
def mk {w : ℕ} : List (Row w) → List ℕ → ℕ → List ℕ
  | [], _, _ => []
  | [_], _, z => [z]
  | r :: s :: C, y, z =>
      if IsBreak P r s then (2 + y.headD 0) :: mk (s :: C) y.tail z else 2 :: mk (s :: C) y z

lemma out_rep {w : ℕ} (r : Row w) (m : ℕ) (u : List (Row w)) :
    out P (List.replicate (m + 1) r ++ u) = List.replicate m (label P r r) ++ out P (r :: u) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.replicate_succ, List.cons_append, show List.replicate (m + 1) r ++ u =
      r :: (List.replicate m r ++ u) by simp [List.replicate_succ], out, ← List.cons_append,
      ← List.replicate_succ, ih]
    simp [List.replicate_succ]

lemma inp_cons_cons {w : ℕ} (r : Row w) (C : List (Row w)) (L : ℕ) (Ls : List ℕ) (hL : 1 ≤ L) :
    inp (r :: C) (L :: Ls) = r :: (List.replicate (L - 1) r ++ inp C Ls) := by
  obtain ⟨m, rfl⟩ : ∃ m, L = m + 1 := ⟨L - 1, by omega⟩
  simp [inp, List.replicate_succ]

lemma out_inp_step {w : ℕ} (r s : Row w) (C : List (Row w)) (L L₂ : ℕ) (Ls : List ℕ)
    (hL : 1 ≤ L) (hL₂ : 1 ≤ L₂) :
    out P (inp (r :: s :: C) (L :: L₂ :: Ls)) =
      List.replicate (L - 1) (label P r r) ++ label P r s :: out P (inp (s :: C) (L₂ :: Ls)) := by
  obtain ⟨m, rfl⟩ : ∃ m, L = m + 1 := ⟨L - 1, by omega⟩
  rw [inp, out_rep, inp_cons_cons _ _ _ _ hL₂, out]
  simp

lemma out_inp_merge {w : ℕ} (r s : Row w) (C : List (Row w)) (L L₂ : ℕ) (Ls : List ℕ)
    (hL : 1 ≤ L) (hL₂ : 1 ≤ L₂) (hb : ¬ IsBreak P r s) :
    out P (inp (r :: s :: C) (L :: L₂ :: Ls)) = out P (inp (s :: C) ((L + L₂) :: Ls)) := by
  unfold IsBreak at hb; push Not at hb
  obtain ⟨h1, h2⟩ := hb
  obtain ⟨m, rfl⟩ : ∃ m, L = m + 1 := ⟨L - 1, by omega⟩
  obtain ⟨m₂, rfl⟩ : ∃ m₂, L₂ = m₂ + 1 := ⟨L₂ - 1, by omega⟩
  have e1 : out P (inp (s :: C) ((m₂ + 1) :: Ls)) =
      List.replicate m₂ (label P s s) ++ out P (s :: inp C Ls) := by rw [inp, out_rep]
  have e2 : out P (inp (s :: C) ((m + 1 + (m₂ + 1)) :: Ls)) =
      List.replicate (m + m₂ + 1) (label P s s) ++ out P (s :: inp C Ls) := by
    rw [inp, show m + 1 + (m₂ + 1) = (m + m₂ + 1) + 1 by ring, out_rep]
  rw [out_inp_step P r s C _ _ Ls hL hL₂, e1, e2, h1, h2, Nat.add_sub_cancel,
    show m + m₂ + 1 = m + (1 + m₂) by ring, List.replicate_add, List.replicate_add]
  simp only [List.append_assoc, List.replicate_one, List.cons_append, List.nil_append]

lemma rep_cancel {L : Type} {g : L} : ∀ {x x' : ℕ} {v v' : List L},
    List.replicate x g ++ v = List.replicate x' g ++ v' →
    v.head? ≠ some g → v'.head? ≠ some g → x = x' ∧ v = v'
  | 0, 0, v, v', h, _, _ => ⟨rfl, by simpa using h⟩
  | x + 1, 0, v, v', h, _, h' => by simp [List.replicate_succ] at h; subst h; simp at h'
  | 0, x' + 1, v, v', h, hv, _ => by simp [List.replicate_succ] at h; subst h; simp at hv
  | x + 1, x' + 1, v, v', h, hv, hv' => by
    simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at h
    obtain ⟨e, e'⟩ := rep_cancel h hv hv'
    exact ⟨by omega, e'⟩

lemma out_inp_head {w : ℕ} (s : Row w) (C : List (Row w)) (L : ℕ) (Ls : List ℕ) (hL : 2 ≤ L) :
    (out P (inp (s :: C) (L :: Ls))).head? = some (label P s s) := by
  obtain ⟨m, rfl⟩ : ∃ m, L = m + 1 + 1 := ⟨L - 2, by omega⟩
  rw [inp, out_rep]; simp [List.replicate_succ]

/-- Injectivity core: equal outputs from the same chain force equal break prefix sums. -/
theorem bps_eq_of_out_eq {w : ℕ} : ∀ (C : List (Row w)) (Ls Ls' : List ℕ),
    C ≠ [] → Ls.length = C.length → Ls'.length = C.length →
    (∀ L ∈ Ls, 2 ≤ L) → (∀ L ∈ Ls', 2 ≤ L) →
    out P (inp C Ls) = out P (inp C Ls') → bps P C Ls = bps P C Ls'
  | [], _, _, h, _, _, _, _, _ => absurd rfl h
  | [r], Ls, Ls', _, _, _, _, _, _ => by
    cases Ls <;> cases Ls' <;> simp [bps]
  | r :: s :: C, Ls, Ls', _, hl, hl', h2, h2', he => by
    obtain ⟨L, L₂, Ls, rfl⟩ : ∃ L L₂ Ls₀, Ls = L :: L₂ :: Ls₀ := by
      match Ls, hl with
      | L :: L₂ :: Ls₀, _ => exact ⟨L, L₂, Ls₀, rfl⟩
    obtain ⟨L', L₂', Ls', rfl⟩ : ∃ L L₂ Ls₀, Ls' = L :: L₂ :: Ls₀ := by
      match Ls', hl' with
      | L :: L₂ :: Ls₀, _ => exact ⟨L, L₂, Ls₀, rfl⟩
    have hL := h2 L (by simp); have hL₂ := h2 L₂ (by simp)
    have hL' := h2' L' (by simp); have hL₂' := h2' L₂' (by simp)
    simp only [List.length_cons] at hl hl'
    by_cases hb : IsBreak P r s
    · rw [out_inp_step P r s C L L₂ Ls (by omega) (by omega),
        out_inp_step P r s C L' L₂' Ls' (by omega) (by omega)] at he
      have hhead := out_inp_head P s C L₂ Ls hL₂
      have hhead' := out_inp_head P s C L₂' Ls' hL₂'
      have key : L - 1 = L' - 1 ∧
          out P (inp (s :: C) (L₂ :: Ls)) = out P (inp (s :: C) (L₂' :: Ls')) := by
        by_cases hT : label P r s = label P r r
        · have hss : label P s s ≠ label P r r := by
            intro e; exact hb ⟨hT.symm, by rw [hT, e]⟩
          rw [hT] at he
          have rc : ∀ (x : ℕ) (u : List (Fin w → Bool)), List.replicate x (label P r r) ++
              label P r r :: u = List.replicate (x + 1) (label P r r) ++ u := by
            intro x u; rw [List.replicate_succ', List.append_assoc]; rfl
          rw [rc, rc] at he
          have := rep_cancel (g := label P r r) he
            (by rw [hhead]; simpa using hss) (by rw [hhead']; simpa using hss)
          exact ⟨by omega, this.2⟩
        · have := rep_cancel he (by simpa using hT) (by simpa using hT)
          exact ⟨this.1, (List.cons.inj this.2).2⟩
      have ih := bps_eq_of_out_eq (s :: C) (L₂ :: Ls) (L₂' :: Ls') (by simp) (by simpa using hl)
        (by simpa using hl') (fun x hx => h2 x (by simp_all)) (fun x hx => h2' x (by simp_all))
        key.2
      have hLL : L = L' := by omega
      simp only [bps, if_pos hb, ih, hLL]
    · rw [out_inp_merge P r s C L L₂ Ls (by omega) (by omega) hb,
        out_inp_merge P r s C L' L₂' Ls' (by omega) (by omega) hb] at he
      have ih := bps_eq_of_out_eq (s :: C) ((L + L₂) :: Ls) ((L' + L₂') :: Ls') (by simp)
        (by simpa using hl) (by simpa using hl')
        (fun x hx => by
          rcases List.mem_cons.1 hx with rfl | hx
          · omega
          · exact h2 x (by simp [hx]))
        (fun x hx => by
          rcases List.mem_cons.1 hx with rfl | hx
          · omega
          · exact h2' x (by simp [hx]))
        he
      have merge : ∀ (L L₂ : ℕ) (Ls : List ℕ),
          bps P (r :: s :: C) (L :: L₂ :: Ls) = bps P (s :: C) ((L + L₂) :: Ls) := by
        intro L L₂ Ls
        cases C with
        | nil => simp [bps, hb]
        | cons t C =>
          simp only [bps, if_neg hb, List.nil_append, List.map_append, List.map_map]
          split_ifs <;> simp [Function.comp_def, add_assoc]
      rw [merge, merge, ih]

lemma bps_mk_inj {w : ℕ} : ∀ (C : List (Row w)) (y y' : List ℕ) (z z' : ℕ),
    y.length = breaks P C → y'.length = breaks P C →
    bps P C (mk P C y z) = bps P C (mk P C y' z') → y = y'
  | [], y, y', _, _, hy, hy', _ => by
    simp [breaks] at hy hy'; simp [hy, hy']
  | [r], y, y', _, _, hy, hy', _ => by
    simp [breaks] at hy hy'; simp [hy, hy']
  | r :: s :: C, y, y', z, z', hy, hy', he => by
    simp only [breaks] at hy hy'
    by_cases hb : IsBreak P r s
    · simp only [if_pos hb] at hy hy'
      obtain ⟨y₀, y, rfl⟩ : ∃ a t, y = a :: t := by
        cases y with
        | nil => simp only [List.length_nil] at hy; omega
        | cons a t => exact ⟨a, t, rfl⟩
      obtain ⟨y₀', y', rfl⟩ : ∃ a t, y' = a :: t := by
        cases y' with
        | nil => simp only [List.length_nil] at hy'; omega
        | cons a t => exact ⟨a, t, rfl⟩
      simp only [mk, if_pos hb, List.headD_cons, List.tail_cons, bps, List.singleton_append,
        List.cons.injEq] at he
      obtain ⟨h0, ht⟩ := he
      have h0' : y₀ = y₀' := by omega
      subst h0'
      have := List.map_injective_iff.2 (add_right_injective (2 + y₀)) ht
      rw [bps_mk_inj (s :: C) y y' z z' (by simp at hy; omega) (by simp at hy'; omega) this]
    · simp only [if_neg hb, zero_add] at hy hy'
      simp only [mk, if_neg hb, bps, List.nil_append] at he
      exact bps_mk_inj (s :: C) y y' z z' hy hy'
        (List.map_injective_iff.2 (add_right_injective 2) he)

lemma mk_length {w : ℕ} : ∀ (C : List (Row w)) (y : List ℕ) (z : ℕ), (mk P C y z).length = C.length
  | [], _, _ => rfl
  | [_], _, _ => rfl
  | r :: s :: C, y, z => by
    simp only [mk]; split_ifs <;> simp [mk_length (s :: C)]

lemma mk_ge {w : ℕ} : ∀ (C : List (Row w)) (y : List ℕ) (z : ℕ), 2 ≤ z → ∀ L ∈ mk P C y z, 2 ≤ L
  | [], _, _, _ => by simp [mk]
  | [_], _, _, hz => by simpa [mk] using hz
  | r :: s :: C, y, z, hz => by
    simp only [mk]
    split_ifs
    · intro L hL; rcases List.mem_cons.1 hL with rfl | hL
      · omega
      · exact mk_ge (s :: C) _ z hz L hL
    · intro L hL; rcases List.mem_cons.1 hL with rfl | hL
      · omega
      · exact mk_ge (s :: C) _ z hz L hL

lemma mk_sum {w : ℕ} : ∀ (C : List (Row w)) (y : List ℕ) (z : ℕ), C ≠ [] →
    y.length = breaks P C → (mk P C y z).sum = 2 * (C.length - 1) + y.sum + z
  | [], _, _, h, _ => absurd rfl h
  | [_], y, z, _, hy => by simp [breaks] at hy; simp [mk, hy]
  | r :: s :: C, y, z, _, hy => by
    simp only [breaks] at hy
    simp only [mk]
    split_ifs with hb
    · simp only [if_pos hb] at hy
      obtain ⟨y₀, y, rfl⟩ : ∃ a t, y = a :: t := by
        cases y with
        | nil => simp only [List.length_nil] at hy; omega
        | cons a t => exact ⟨a, t, rfl⟩
      have := mk_sum (s :: C) y z (by simp) (by simp at hy; omega)
      simp only [List.headD_cons, List.tail_cons, List.sum_cons, List.length_cons] at this ⊢
      omega
    · simp only [if_neg hb] at hy
      have := mk_sum (s :: C) y z (by simp) (by omega)
      simp only [List.sum_cons, List.length_cons] at this ⊢
      omega

lemma inp_length {w : ℕ} : ∀ (C : List (Row w)) (Ls : List ℕ), Ls.length = C.length →
    (inp C Ls).length = Ls.sum
  | [], [], _ => rfl
  | r :: C, L :: Ls, h => by
    simp only [inp, List.length_append, List.length_replicate, List.sum_cons]
    rw [inp_length C Ls (by simpa using h)]

lemma Dd_rep {α : Type} (r : α) (v C : List α) (h : Dd (r :: v) C) :
    ∀ m, Dd (List.replicate (m + 1) r ++ v) C
  | 0 => by simpa using h
  | m + 1 => by
    have := Dd.dup r (List.replicate m r ++ v) C (by simpa [List.replicate_succ] using Dd_rep r v C h m)
    simpa [List.replicate_succ] using this

lemma Dd_inp {w : ℕ} : ∀ (C : List (Row w)) (Ls : List ℕ), C ≠ [] → C.IsChain RowLt →
    Ls.length = C.length → (∀ L ∈ Ls, 1 ≤ L) → Dd (inp C Ls) C
  | [], _, h, _, _, _ => absurd rfl h
  | [r], Ls, _, _, hl, h1 => by
    obtain ⟨L, rfl⟩ : ∃ L, Ls = [L] := by
      match Ls, hl with
      | [L], _ => exact ⟨L, rfl⟩
    obtain ⟨m, rfl⟩ : ∃ m, L = m + 1 := ⟨L - 1, by have := h1 L (by simp); omega⟩
    simpa [inp] using Dd_rep r [] [r] (Dd.single r) m
  | r :: s :: C, Ls, _, hc, hl, h1 => by
    obtain ⟨L, Ls, rfl⟩ : ∃ L Ls₀, Ls = L :: Ls₀ := by
      match Ls, hl with
      | L :: Ls₀, _ => exact ⟨L, Ls₀, rfl⟩
    obtain ⟨hrs, hc'⟩ := List.isChain_cons_cons.1 hc
    have ih := Dd_inp (s :: C) Ls (by simp) hc' (by simpa using hl)
      (fun x hx => h1 x (by simp [hx]))
    obtain ⟨L₂, Ls₂, rfl⟩ : ∃ L Ls₀, Ls = L :: Ls₀ := by
      match Ls, hl with
      | L :: Ls₀, _ => exact ⟨L, Ls₀, rfl⟩
    rw [inp_cons_cons _ _ _ _ (h1 L₂ (by simp))] at ih
    have hk := Dd.keep r s _ C (fun e => by subst e; exact lt_irrefl _ hrs) ih
    obtain ⟨m, rfl⟩ : ∃ m, L = m + 1 := ⟨L - 1, by have := h1 L (by simp); omega⟩
    have := Dd_rep r _ _ hk m
    rw [inp, inp_cons_cons _ _ _ _ (h1 L₂ (by simp))]
    exact this

lemma inp_isInput {w : ℕ} (C : List (Row w)) (Ls : List ℕ) (hne : C ≠ []) (hC : Admissible C)
    (hl : Ls.length = C.length) (h1 : ∀ L ∈ Ls, 1 ≤ L) : IsInput (inp C Ls) := by
  have hd := Dd_inp C Ls hne hC.1 hl h1
  exact ⟨hd.chain_rev hC.1, fun j => hd.colLe_rev _ (hC.2 j)⟩

/-- Lower bound of Theorem 1: for `n ≥ 2k`, with `k` the length of an optimal chain,
`a P w n ≥ (q + 1) ^ D` where `q = (n - 2k) / D`. -/
theorem le_a (w : ℕ) : ∃ k : ℕ, ∀ n, 2 * k ≤ n → ((n - 2 * k) / D P w + 1) ^ D P w ≤ a P w n := by
  -- an optimal admissible chain, made nonempty
  have hbdd : BddAbove {n | ∃ C : List (Row w), Admissible C ∧ breaks P C = n} :=
    ⟨Fintype.card (Row w), by rintro _ ⟨C, hC, rfl⟩; exact breaks_le_card P C hC⟩
  have hne : {n | ∃ C : List (Row w), Admissible C ∧ breaks P C = n}.Nonempty :=
    ⟨0, [], ⟨List.isChain_nil, fun _ => trivial⟩, by simp [breaks]⟩
  obtain ⟨C₀, hC₀, hD₀⟩ := Nat.sSup_mem hne hbdd
  obtain ⟨C, hCne, hC, hD⟩ : ∃ C : List (Row w), C ≠ [] ∧ Admissible C ∧ breaks P C = D P w := by
    by_cases h : C₀ = []
    · subst h
      refine ⟨[fun _ => false], by simp, ⟨List.isChain_singleton _, fun j => ?_⟩, ?_⟩
      · exact Or.inr ⟨rfl, trivial⟩
      · simp only [breaks] at hD₀ ⊢; exact hD₀
    · exact ⟨C₀, h, hC₀, hD₀⟩
  refine ⟨C.length, fun n hn => ?_⟩
  set B := D P w
  set q := (n - 2 * C.length) / B
  have hk : 1 ≤ C.length := List.length_pos_iff.2 hCne
  -- parameters
  let yl : (Fin B → Fin (q + 1)) → List ℕ := fun y => List.ofFn fun i => (y i : ℕ)
  have hylen : ∀ y, (yl y).length = breaks P C := by intro y; simp [yl, hD, B]
  have hysum : ∀ y, (yl y).sum ≤ n - 2 * C.length := by
    intro y
    have : (yl y).sum ≤ B * q := by
      simp only [yl, List.sum_ofFn]
      calc ∑ i, ((y i : ℕ)) ≤ ∑ _i : Fin B, q := Finset.sum_le_sum fun i _ => Nat.lt_succ_iff.1 (y i).2
        _ = B * q := by simp
    exact this.trans (by rcases Nat.eq_zero_or_pos B with h | h
                         · simp [h]
                         · exact Nat.mul_div_le _ _)
  let zz : (Fin B → Fin (q + 1)) → ℕ := fun y => n + 1 - 2 * (C.length - 1) - (yl y).sum
  have hz : ∀ y, 2 ≤ zz y := by intro y; have := hysum y; simp only [zz]; omega
  let Φ : (Fin B → Fin (q + 1)) → List (Fin w → Bool) := fun y => out P (inp C (mk P C (yl y) (zz y)))
  have hΦinj : Function.Injective Φ := by
    intro y y' he
    have hb := bps_eq_of_out_eq P C _ _ hCne (mk_length P _ _ _) (mk_length P _ _ _)
      (mk_ge P C _ _ (hz y)) (mk_ge P C _ _ (hz y')) he
    have := bps_mk_inj P C _ _ _ _ (hylen y) (hylen y') hb
    funext i
    exact Fin.ext (by simpa [yl] using congrArg (fun l => l[i]?) this)
  have hrange : Set.range Φ ⊆ {o | ∃ l : List (Row w), l.length = n + 1 ∧ IsInput l ∧ out P l = o} := by
    rintro _ ⟨y, rfl⟩
    refine ⟨_, ?_, inp_isInput C _ hCne hC (mk_length P _ _ _)
      (fun L hL => by have := mk_ge P C _ _ (hz y) L hL; omega), rfl⟩
    rw [inp_length C _ (mk_length P _ _ _), mk_sum P C _ _ hCne (hylen y)]
    have := hysum y; simp only [zz]; omega
  have hfin : {o | ∃ l : List (Row w), l.length = n + 1 ∧ IsInput l ∧ out P l = o}.Finite :=
    (List.finite_length_eq _ n).subset (by
      rintro _ ⟨l, hl, -, rfl⟩; simp [out_length, hl])
  calc (q + 1) ^ B = Nat.card (Fin B → Fin (q + 1)) := by simp
    _ = (Set.range Φ).ncard := by
        rw [← Set.image_univ, Set.ncard_image_of_injective _ hΦinj, Set.ncard_univ]
    _ ≤ a P w n := Set.ncard_le_ncard hrange hfin

/-- **Theorem 1.** For every predicate `P` and width `w`, `a P w n = Θ(n ^ D P w)`:
there are constants `K, N` with `n ^ D ≤ K * a(n)` and `a(n) ≤ K * n ^ D` for all `n ≥ N`. -/
theorem a_theta (w : ℕ) :
    ∃ K N : ℕ, ∀ n ≥ N, n ^ D P w ≤ K * a P w n ∧ a P w n ≤ K * n ^ D P w := by
  obtain ⟨k, hk⟩ := le_a P w
  set B := D P w
  set K₁ := (B + 1) * Fintype.card (Fin w → Bool) ^ (2 * B + 1) * 2 ^ B
  refine ⟨max K₁ ((2 * B) ^ B), 4 * k + 1, fun n hn => ⟨?_, ?_⟩⟩
  · have hlow := hk n (by omega)
    set q := (n - 2 * k) / B
    have hnq : n ^ B ≤ (2 * B) ^ B * (q + 1) ^ B := by
      rcases Nat.eq_zero_or_pos B with h | h
      · simp [h]
      · have hdiv : n - 2 * k < B * (q + 1) := by
          have := Nat.lt_mul_div_succ (n - 2 * k) h; simpa [q, mul_comm] using this
        have : n ≤ 2 * B * (q + 1) := by
          have : n ≤ 2 * (n - 2 * k) := by omega
          nlinarith
        rw [← mul_pow]; exact Nat.pow_le_pow_left this B
    calc n ^ B ≤ (2 * B) ^ B * (q + 1) ^ B := hnq
      _ ≤ (2 * B) ^ B * a P w n := Nat.mul_le_mul_left _ hlow
      _ ≤ max K₁ ((2 * B) ^ B) * a P w n := Nat.mul_le_mul_right _ (le_max_right _ _)
  · calc a P w n ≤ (B + 1) * Fintype.card (Fin w → Bool) ^ (2 * B + 1) * (n + 1) ^ B := a_le P w n
      _ ≤ (B + 1) * Fintype.card (Fin w → Bool) ^ (2 * B + 1) * (2 ^ B * n ^ B) := by
          refine Nat.mul_le_mul_left _ ?_
          rw [← mul_pow]; exact Nat.pow_le_pow_left (by omega) B
      _ = K₁ * n ^ B := by ring
      _ ≤ max K₁ ((2 * B) ^ B) * n ^ B := Nat.mul_le_mul_right _ (le_max_left _ _)

/-! ## Theorem 3: the doubling law under condition (T)

For a window (pair of adjacent entries) `x` of an upper row and `y` of the lower row, the block is
*quiet* when `p(x) = P(x,y) = p(y)` with `p(x) = P(x,x)`; a step of a chain is a break exactly when
some block is not quiet. When the binary counter goes from one row to the next row in lexicographic
order, every window either stays or advances one step along the cycle `00 → 01 → 10 → 11 → 00`.
Condition (T) says: a forward walk along this cycle whose steps are all quiet has quiet endpoints.
Under (T) the chain of all rows is optimal (`D = E`) and `D (w + 1) = 2 D w + δ` for `w ≥ 2`. -/

/-- The window of row `r` at block position `j`. -/
def win {w : ℕ} (r : Row w) (j : Fin w) : Bool × Bool := (r j.castSucc, r j.succ)

/-- The block with windows `x` (top) and `y` (bottom) is quiet: `p x = P x y = p y`. -/
def Quiet (x y : Bool × Bool) : Prop :=
  P x.1 x.2 x.1 x.2 = P x.1 x.2 y.1 y.2 ∧ P x.1 x.2 y.1 y.2 = P y.1 y.2 y.1 y.2

instance (x y : Bool × Bool) : Decidable (Quiet P x y) := by unfold Quiet; infer_instance

/-- The window cycle `00 → 01 → 10 → 11 → 00`. -/
def nxt : Bool × Bool → Bool × Bool
  | (false, false) => (false, true)
  | (false, true) => (true, false)
  | (true, false) => (true, true)
  | (true, true) => (false, false)

/-- Condition (T): every forward walk along the window cycle with quiet steps has quiet endpoints. -/
def CondT : Prop :=
  ∀ x y, Relation.ReflTransGen (fun a b => b = nxt a ∧ Quiet P a b) x y → Quiet P x y

/-- The increment `δ` of the doubling law. -/
def delta : ℕ :=
  if Quiet P (false, true) (true, false) ∧ Quiet P (true, true) (false, false) then
    (if Quiet P (false, false) (false, true) then 0 else 1) +
      (if Quiet P (true, false) (true, true) then 0 else 1)
  else 1

lemma delta_le_two : delta P ≤ 2 := by unfold delta; split_ifs <;> simp

/-- All rows of width `w` in lexicographic order. -/
def allRows : (w : ℕ) → List (Row w)
  | 0 => [fun _ => false, fun _ => true]
  | w + 1 => (allRows w).map (pre false) ++ (allRows w).map (pre true)

lemma not_isBreak_iff {w : ℕ} (u v : Row w) :
    ¬ IsBreak P u v ↔ ∀ j, Quiet P (win u j) (win v j) := by
  unfold IsBreak
  rw [not_not]
  constructor
  · rintro ⟨h1, h2⟩ j; exact ⟨congrFun h1 j, congrFun h2 j⟩
  · intro h; exact ⟨funext fun j => (h j).1, funext fun j => (h j).2⟩

@[simp] lemma win_pre_zero {w : ℕ} (b : Bool) (r : Row w) : win (pre b r) 0 = (b, r 0) := rfl
@[simp] lemma win_pre_succ {w : ℕ} (b : Bool) (r : Row w) (k : Fin w) :
    win (pre b r) k.succ = win r k := by
  simp [win]

lemma pre_const {w : ℕ} (b : Bool) : pre b (fun _ => b : Row w) = fun _ => b := by
  funext i; refine Fin.cases rfl (fun _ => rfl) i

lemma quiet_refl (x : Bool × Bool) : Quiet P x x := ⟨rfl, rfl⟩

lemma isBreak_pre_iff {w : ℕ} (b : Bool) (x y : Row w) (h : x 0 = y 0) :
    IsBreak P (pre b x) (pre b y) ↔ IsBreak P x y := by
  rw [← not_iff_not, not_isBreak_iff, not_isBreak_iff, Fin.forall_fin_succ]
  simp only [win_pre_zero, win_pre_succ, h, quiet_refl, true_and]

lemma allRows_head (w : ℕ) : (allRows w).head? = some (fun _ => false) := by
  induction w with
  | zero => rfl
  | succ w ih =>
    simp only [allRows, List.head?_append, List.head?_map, ih, Option.map_some, pre_const]
    rfl

lemma allRows_getLast (w : ℕ) : (allRows w).getLast? = some (fun _ => true) := by
  induction w with
  | zero => rfl
  | succ w ih =>
    rw [allRows, List.getLast?_append, List.getLast?_map, ih]
    simp [pre_const]

lemma ones_mem (w : ℕ) : (fun _ => true : Row w) ∈ allRows w :=
  List.mem_of_mem_getLast? (allRows_getLast w)

lemma mem_allRows : ∀ (w : ℕ) (r : Row w), r ∈ allRows w
  | 0, r => by
    have : r = fun _ => r 0 := funext fun i => by
      rw [show i = 0 from Fin.ext (by have := i.isLt; omega)]
    rw [this]; cases r 0 <;> simp [allRows]
  | w + 1, r => by
    have e : r = pre (r 0) (Fin.tail r) := (Fin.cons_self_tail r).symm
    rw [e]
    simp only [allRows, List.mem_append, List.mem_map]
    cases r 0
    · exact Or.inl ⟨_, mem_allRows w _, rfl⟩
    · exact Or.inr ⟨_, mem_allRows w _, rfl⟩

lemma rowLt_first {w : ℕ} {u v : Row w} (h : RowLt u v) : u 0 = v 0 ∨ (u 0 = false ∧ v 0 = true) := by
  obtain ⟨i, hi, hlt⟩ := h
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨k, rfl⟩
  · right; have h' : u 0 < v 0 := hlt; revert h'; cases u 0 <;> cases v 0 <;> decide
  · left; exact hi 0 (Fin.succ_pos k)

/-- Consecutive rows of `allRows` are lexicographically increasing, and each window stays or
advances one step along the cycle. -/
def StepOK {w : ℕ} (u v : Row w) : Prop :=
  RowLt u v ∧ ∀ j, win v j = win u j ∨ win v j = nxt (win u j)

lemma allRows_step : ∀ w, (allRows w).IsChain (@StepOK w)
  | 0 => by
    refine List.isChain_pair.2 ⟨?_, fun j => j.elim0⟩
    show Pi.Lex (· < ·) (· < ·) _ _
    exact ⟨0, fun j hj => absurd hj (Fin.not_lt_zero j), by decide⟩
  | w + 1 => by
    have ih := allRows_step w
    have half : ∀ b, ((allRows w).map (pre b)).IsChain (@StepOK (w + 1)) := by
      intro b
      rw [List.isChain_map]
      refine ih.imp fun u v ⟨hlt, hst⟩ => ⟨(rowLt_cons_cons _ _ _ _).2 (Or.inr ⟨rfl, hlt⟩), ?_⟩
      intro j
      refine Fin.cases ?_ (fun k => ?_) j
      · simp only [win_pre_zero]
        rcases rowLt_first hlt with e | ⟨e1, e2⟩
        · left; rw [e]
        · right; rw [e1, e2]; cases b <;> rfl
      · simp only [win_pre_succ]; exact hst k
    rw [allRows, List.isChain_append]
    refine ⟨half false, half true, fun x hx y hy => ?_⟩
    rw [List.getLast?_map, allRows_getLast] at hx
    rw [List.head?_map, allRows_head] at hy
    simp only [Option.map_some, Option.mem_def, Option.some.injEq] at hx hy
    subst hx; subst hy
    refine ⟨(rowLt_cons_cons _ _ _ _).2 (Or.inl (by decide)), fun j => Or.inr ?_⟩
    refine Fin.cases ?_ (fun k => ?_) j
    · rfl
    · simp [win]; rfl

lemma allRows_admissible : ∀ w, Admissible (allRows w)
  | 0 => ⟨(allRows_step 0).imp fun _ _ h => h.1, fun j => j.elim0⟩
  | w + 1 => by
    refine ⟨(allRows_step (w + 1)).imp fun _ _ h => h.1, fun j => ?_⟩
    have ih := allRows_admissible w
    refine Fin.cases ?_ (fun k => ?_) j
    · simp only [allRows, List.map_append, List.map_map, Function.comp_def, Fin.castSucc_zero,
        pre_zero, pre_succ]
      exact colLe_of_exists _ ⟨(false, true), List.mem_map.2 ⟨_, ones_mem w, rfl⟩, rfl⟩
        (fun p hp => by obtain ⟨q, -, rfl⟩ := List.mem_map.1 hp; rfl)
    · simp only [allRows, List.map_append, List.map_map, Function.comp_def, ← Fin.succ_castSucc,
        pre_succ]
      exact colLe_append (ih.2 k) (ih.2 k)

lemma breaks_split {w : ℕ} (c : Row w) : ∀ (l₁ l₂ : List (Row w)),
    breaks P (l₁ ++ c :: l₂) = breaks P (l₁ ++ [c]) + breaks P (c :: l₂)
  | [], l₂ => by simp [breaks]
  | [x], l₂ => by simp [breaks]
  | x :: y :: t, l₂ => by
    have := breaks_split c (y :: t) l₂
    simp only [List.cons_append, breaks] at this ⊢
    omega

lemma breaks_join {w : ℕ} (a b : Row w) : ∀ (l₁ l₂ : List (Row w)),
    l₁.getLast? = some a → l₂.head? = some b →
    breaks P (l₁ ++ l₂) = breaks P l₁ + (if IsBreak P a b then 1 else 0) + breaks P l₂
  | [], _, h, _ => by simp at h
  | [x], l₂, h, h' => by
    obtain ⟨t, rfl⟩ : ∃ t, l₂ = b :: t := by
      cases l₂ with
      | nil => simp at h'
      | cons y t => simp at h'; exact ⟨t, by rw [h']⟩
    simp at h; subst h
    simp [breaks]
  | x :: y :: t, l₂, h, h' => by
    have := breaks_join a b (y :: t) l₂ (by simpa using h) h'
    simp only [List.cons_append, breaks] at this ⊢
    omega

lemma rtg_step {w : ℕ} {x y : Row w} (hs : StepOK x y) (hb : ¬ IsBreak P x y) (j : Fin w) :
    Relation.ReflTransGen (fun a b => b = nxt a ∧ Quiet P a b) (win x j) (win y j) := by
  have hq := (not_isBreak_iff P x y).1 hb j
  rcases hs.2 j with e | e
  · rw [e]
  · exact Relation.ReflTransGen.single ⟨e, hq⟩

lemma rtg_seg {w : ℕ} : ∀ (A : List (Row w)) (x c : Row w),
    (x :: A ++ [c]).IsChain StepOK → breaks P (x :: A ++ [c]) = 0 →
    ∀ j, Relation.ReflTransGen (fun a b => b = nxt a ∧ Quiet P a b) (win x j) (win c j)
  | [], x, c, hc, hb, j => by
    have hs := List.isChain_pair.1 hc
    have : ¬ IsBreak P x c := by
      intro h; simp [breaks, h] at hb
    exact rtg_step P hs this j
  | y :: A, x, c, hc, hb, j => by
    simp only [List.cons_append] at hc hb
    obtain ⟨hxy, hc'⟩ := List.isChain_cons_cons.1 hc
    simp only [breaks] at hb
    have h1 : ¬ IsBreak P x y := by intro h; simp [h] at hb
    have h2 : breaks P (y :: (A ++ [c])) = 0 := by omega
    exact (rtg_step P hxy h1 j).trans (rtg_seg A y c (by simpa using hc') (by simpa using h2) j)

lemma seg_break (hT : CondT P) {w : ℕ} (A : List (Row w)) (x c : Row w)
    (hc : (x :: A ++ [c]).IsChain StepOK) (hb : IsBreak P x c) : 1 ≤ breaks P (x :: A ++ [c]) := by
  by_contra h
  exact ((not_isBreak_iff P x c).2 fun j => hT _ _ (rtg_seg P A x c hc (by omega) j)) hb

lemma sublist_decomp {α : Type} (c : α) (C : List α) : ∀ (L : List α), List.Sublist (c :: C) L →
    ∃ A L'', L = A ++ c :: L'' ∧ List.Sublist C L''
  | [], h => by simp at h
  | y :: Y, h => by
    cases h with
    | cons _ h =>
      obtain ⟨A, L'', rfl, hC⟩ := sublist_decomp c C Y h
      exact ⟨y :: A, L'', rfl, hC⟩
    | cons_cons _ h => exact ⟨[], Y, rfl, h⟩

lemma breaks_sublist (hT : CondT P) {w : ℕ} : ∀ (n : ℕ) (x : Row w) (L C : List (Row w)),
    L.length ≤ n → (x :: L).IsChain StepOK → List.Sublist C L → breaks P (x :: C) ≤ breaks P (x :: L)
  | _, x, L, [], _, _, _ => by simp [breaks]
  | 0, x, L, c :: C, hn, _, hs => by
    have := hs.length_le; simp at this; omega
  | n + 1, x, L, c :: C, hn, hc, hs => by
    obtain ⟨A, L'', rfl, hC⟩ := sublist_decomp c C L hs
    have hsplit : (x :: (A ++ c :: L'')) = (x :: A ++ [c]) ++ L'' := by simp
    have hpre : (x :: A ++ [c]).IsChain StepOK := by
      rw [hsplit] at hc; exact (List.isChain_append.1 hc).1
    have hsuf : (c :: L'').IsChain StepOK := by
      have e : (x :: (A ++ c :: L'')) = (x :: A) ++ (c :: L'') := by simp
      rw [e] at hc; exact (List.isChain_append.1 hc).2.1
    have ih := breaks_sublist hT n c L'' C (by simp at hn; omega) hsuf hC
    have hseg : (if IsBreak P x c then 1 else 0) ≤ breaks P (x :: A ++ [c]) := by
      split_ifs with hb
      · exact seg_break P hT A x c hpre hb
      · exact Nat.zero_le _
    have e2 : breaks P (x :: (A ++ c :: L'')) = breaks P (x :: A ++ [c]) + breaks P (c :: L'') := by
      have := breaks_split P c (x :: A) L''
      simpa using this
    simp only [breaks]
    omega

lemma breaks_le_allRows (hT : CondT P) {w : ℕ} (C : List (Row w)) (hC : C.IsChain RowLt) :
    breaks P C ≤ breaks P (allRows w) := by
  have : Std.Antisymm (@RowLe w) := ⟨fun a b h1 h2 => toLex.injective (le_antisymm h1 h2)⟩
  have htr : Trans (@RowLt w) RowLt RowLt := ⟨fun h1 h2 => lt_trans h1 h2⟩
  have hpw : C.Pairwise RowLt := List.isChain_iff_pairwise.1 hC
  have hpwA : (allRows w).Pairwise RowLt :=
    List.isChain_iff_pairwise.1 ((allRows_step w).imp fun _ _ h => h.1)
  have hsub : List.Sublist C (allRows w) :=
    List.sublist_of_subperm_of_pairwise (r := @RowLe w)
      (List.Nodup.subperm
        (show C.Nodup from hpw.imp fun {a b} (h : RowLt a b) (e : a = b) => by
          subst e; exact lt_irrefl _ h)
        fun r _ => mem_allRows w r)
      (hpw.imp fun h => le_of_lt h) (hpwA.imp fun h => le_of_lt h)
  cases C with
  | nil => simp [breaks]
  | cons c C =>
    obtain ⟨A, L'', hA, hC'⟩ := sublist_decomp c C _ hsub
    have hsuf : (c :: L'').IsChain StepOK := by
      have := allRows_step w; rw [hA] at this; exact (List.isChain_append.1 this).2.1
    have h1 := breaks_sublist P hT L''.length c L'' C le_rfl hsuf hC'
    have h2 := breaks_append P A (c :: L'')
    rw [hA]; omega

/-- **Theorem 3a.** Under condition (T), the chain of all rows is optimal: `D P w = E P w`. -/
theorem D_eq_allRows (hT : CondT P) (w : ℕ) : D P w = breaks P (allRows w) := by
  have hbdd : BddAbove {n | ∃ C : List (Row w), Admissible C ∧ breaks P C = n} :=
    ⟨Fintype.card (Row w), by rintro _ ⟨C, hC, rfl⟩; exact breaks_le_card P C hC⟩
  have hne : {n | ∃ C : List (Row w), Admissible C ∧ breaks P C = n}.Nonempty :=
    ⟨0, [], ⟨List.isChain_nil, fun _ => trivial⟩, by simp [breaks]⟩
  refine le_antisymm (csSup_le hne ?_) (le_csSup hbdd ⟨allRows w, allRows_admissible w, rfl⟩)
  rintro _ ⟨C, hC, rfl⟩
  exact breaks_le_allRows P hT C hC.1

lemma breaks_map_pre_const {w : ℕ} (b a : Bool) :
    ∀ L : List (Row w), (∀ x ∈ L, x 0 = a) → breaks P (L.map (pre b)) = breaks P L
  | [], _ => rfl
  | [x], _ => rfl
  | x :: y :: t, h => by
    have ih := breaks_map_pre_const b a (y :: t) (fun z hz => h z (by simp [hz]))
    simp only [List.map_cons, breaks] at ih ⊢
    rw [ih]
    have : (if IsBreak P (pre b x) (pre b y) then 1 else 0) = (if IsBreak P x y then 1 else 0) := by
      rw [if_congr (isBreak_pre_iff P b x y (by rw [h x (by simp), h y (by simp)])) rfl rfl]
    omega

lemma mid_break (v : ℕ) (hv : 1 ≤ v) :
    IsBreak P (pre false (fun _ => true : Row v)) (pre true (fun _ => false)) ↔
      ¬ (Quiet P (false, true) (true, false) ∧ Quiet P (true, true) (false, false)) := by
  rw [← not_iff_not, not_not, not_isBreak_iff, Fin.forall_fin_succ]
  simp only [win_pre_zero, win_pre_succ]
  obtain ⟨u, rfl⟩ : ∃ u, v = u + 1 := ⟨v - 1, by omega⟩
  constructor
  · rintro ⟨h0, h⟩; exact ⟨h0, h 0⟩
  · rintro ⟨h0, h⟩; exact ⟨h0, fun _ => h⟩

lemma mid_break_pre (v : ℕ) (hv : 1 ≤ v) (b : Bool) :
    IsBreak P (pre b (pre false (fun _ => true : Row v))) (pre b (pre true (fun _ => false))) ↔
      ¬ (Quiet P (b, false) (b, true) ∧
        (Quiet P (false, true) (true, false) ∧ Quiet P (true, true) (false, false))) := by
  rw [← not_iff_not, not_not, not_isBreak_iff, Fin.forall_fin_succ]
  simp only [win_pre_zero, win_pre_succ, pre_zero]
  rw [← not_isBreak_iff, mid_break P v hv, not_not]

/-- `E (w + 1) = 2 E w + δ` for `w ≥ 2`, for every predicate `P`. -/
theorem allRows_rec (w : ℕ) (hw : 2 ≤ w) :
    breaks P (allRows (w + 1)) = 2 * breaks P (allRows w) + delta P := by
  obtain ⟨v, rfl⟩ : ∃ v, w = v + 1 := ⟨w - 1, by omega⟩
  have hv : 1 ≤ v := by omega
  set A := allRows v
  set m₁ : Row (v + 1) := pre false (fun _ => true)
  set m₂ : Row (v + 1) := pre true (fun _ => false)
  have hA0 : ∀ a, ∀ x ∈ A.map (pre a), x 0 = a := by
    intro a x hx; obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx; rfl
  have hlast : ∀ a, (A.map (pre a)).getLast? = some (pre a (fun _ => true)) := by
    intro a; rw [List.getLast?_map, allRows_getLast]; rfl
  have hhead : ∀ a, (A.map (pre a)).head? = some (pre a (fun _ => false)) := by
    intro a; rw [List.head?_map, allRows_head]; rfl
  -- E(v+1) via its two halves
  have hE1 : breaks P (allRows (v + 1)) = breaks P (A.map (pre false)) +
      (if IsBreak P m₁ m₂ then 1 else 0) + breaks P (A.map (pre true)) :=
    breaks_join P m₁ m₂ _ _ (hlast false) (hhead true)
  -- each prefixed copy of allRows (v+1)
  have hcopy : ∀ b, breaks P ((allRows (v + 1)).map (pre b)) =
      breaks P (A.map (pre false)) + (if IsBreak P (pre b m₁) (pre b m₂) then 1 else 0) +
        breaks P (A.map (pre true)) := by
    intro b
    show breaks P ((A.map (pre false) ++ A.map (pre true)).map (pre b)) = _
    rw [List.map_append, breaks_join P (pre b m₁) (pre b m₂) _ _
      (by rw [List.getLast?_map, hlast]; rfl) (by rw [List.head?_map, hhead]; rfl),
      breaks_map_pre_const P b false _ (hA0 false), breaks_map_pre_const P b true _ (hA0 true)]
  have hE2 : breaks P (allRows (v + 1 + 1)) = breaks P ((allRows (v + 1)).map (pre false)) +
      (if IsBreak P (pre false (fun _ => true : Row (v + 1))) (pre true (fun _ => false))
        then 1 else 0) + breaks P ((allRows (v + 1)).map (pre true)) := by
    show breaks P ((allRows (v + 1)).map (pre false) ++ (allRows (v + 1)).map (pre true)) = _
    exact breaks_join P _ _ _ _
      (by rw [List.getLast?_map, allRows_getLast]; rfl) (by rw [List.head?_map, allRows_head]; rfl)
  rw [hE2, hcopy, hcopy, hE1]
  have j1 := mid_break P v hv
  have j2 := mid_break P (v + 1) (by omega)
  have j3 := mid_break_pre P v hv false
  have j4 := mid_break_pre P v hv true
  unfold delta
  by_cases hq : Quiet P (false, true) (true, false) ∧ Quiet P (true, true) (false, false)
  · have n1 : ¬ IsBreak P m₁ m₂ := fun h => j1.1 h hq
    have n2 : ¬ IsBreak P (pre false (fun _ => true : Row (v + 1))) (pre true (fun _ => false)) :=
      fun h => j2.1 h hq
    rw [if_neg n1, if_neg n2, if_pos hq]
    by_cases q0 : Quiet P (false, false) (false, true) <;>
    by_cases q1 : Quiet P (true, false) (true, true)
    all_goals
      first
      | (rw [if_neg (fun h => j3.1 h ⟨q0, hq⟩)]) | (rw [if_pos (j3.2 (fun h => q0 h.1))])
    all_goals
      first
      | (rw [if_neg (fun h => j4.1 h ⟨q1, hq⟩)]) | (rw [if_pos (j4.2 (fun h => q1 h.1))])
    all_goals simp only [q0, q1, if_true, if_false]; omega
  · have y1 : IsBreak P m₁ m₂ := j1.2 hq
    have y2 : IsBreak P (pre false (fun _ => true : Row (v + 1))) (pre true (fun _ => false)) :=
      j2.2 hq
    rw [if_pos y1, if_pos y2, if_pos (j3.2 (fun h => hq h.2)), if_pos (j4.2 (fun h => hq h.2)),
      if_neg hq]
    omega

/-- **Theorem 3 (doubling law under (T)).** If `P` satisfies condition (T), then for every
`w ≥ 2`, `D P (w + 1) = 2 * D P w + delta P`, with `delta P ∈ {0, 1, 2}`. -/
theorem doubling_law (hT : CondT P) (w : ℕ) (hw : 2 ≤ w) :
    D P (w + 1) = 2 * D P w + delta P := by
  rw [D_eq_allRows P hT, D_eq_allRows P hT, allRows_rec P w hw]

end IndicatorDegrees

#print axioms IndicatorDegrees.two_mul_D_le
#print axioms IndicatorDegrees.a_theta
#print axioms IndicatorDegrees.D_eq_allRows
#print axioms IndicatorDegrees.doubling_law
