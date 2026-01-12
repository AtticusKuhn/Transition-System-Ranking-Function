import Autoomaton.imperative_single_loop_dsl
import Autoomaton.NatRF

/-! ## Single-loop imperative examples

This file contains small end-to-end examples:
- build a `Program` using `slprog| while ... do ...`,
- compile it to a Büchi automaton with `StatementToAutomaton`,
- prove fair-emptiness (termination), or exhibit a fair run (non-emptiness).
-/

namespace ImperativeSingleLoopExamples

private def σ0 : List.Vector (Fin 2) 0 := List.Vector.nil

/-- A program whose loop condition is always false (`0 < 0`). -/
def progAlwaysFalse : Program 2 0 :=
  (slprog| while 0 < 0 do skip)

/-- A program whose loop condition is always true (`0 < 1`). -/
def progAlwaysTrue : Program 2 0 :=
  (slprog| while 0 < 1 do skip)


/-- A program that increments `v[0]` until the loop condition `v[0] < 90` becomes false. -/
def progCountUp : Program 100 1 :=
  (slprog|
    while v[0] < 90 do
      v[0] := v[0] + 1
      )
private lemma progAlwaysFalse_step_to_halt (r : Run (StatementToAutomaton progAlwaysFalse)) :
    r.f 1 = .halt := by
  have hstep : transitions progAlwaysFalse (r.f 0) (r.f 1) := by
    simpa [StatementToAutomaton] using r.is_valid 0
  cases h0 : r.f 0 with
  | halt =>
      cases h1 : r.f 1 with
      | halt => rfl
      | variableValues v =>
          have : transitions progAlwaysFalse .halt (.variableValues v) := by
            simpa [h0, h1] using hstep
          cases this
  | variableValues v =>
      have hstep' : transitions progAlwaysFalse (.variableValues v) (r.f 1) := by
        simpa [h0] using hstep
      cases h1 : r.f 1 with
      | halt => rfl
      | variableValues w =>
          have hstep'' : transitions progAlwaysFalse (.variableValues v) (.variableValues w) := by
            simpa [h1] using hstep'
          cases hstep'' with
          | condTrue _v hv =>
              simp [progAlwaysFalse] at hv
              contradiction


private lemma progAlwaysFalse_halts_from_one (r : Run (StatementToAutomaton progAlwaysFalse)) :
    ∀ n : Nat, r.f n.succ = .halt := by
  intro n
  induction' n with n ih
  · simpa using progAlwaysFalse_step_to_halt r
  ·
    have hstep : transitions progAlwaysFalse (r.f n.succ) (r.f n.succ.succ) := by
      simpa [StatementToAutomaton] using r.is_valid n.succ
    have hstep' : transitions progAlwaysFalse .halt (r.f n.succ.succ) := by
      simpa [ih] using hstep
    cases hnext : r.f n.succ.succ with
    | halt => rfl
    | variableValues v =>
        have : transitions progAlwaysFalse .halt (.variableValues v) := by
          simpa [hnext] using hstep'
        cases this
-- finite_fairempty_iff_rankingfunction

theorem progAlwaysFalse_isFairEmpty2 :
    (StatementToAutomaton progAlwaysFalse).IsFairEmpty := by
    rw [finite_fairempty_iff_rankingfunction]
    exact ⟨⟨
      fun (ps : ProgramState 2 0) => match ps with
        | .halt => 0
        | _ => 1,
      fun _ => True,
      by simp only [decide_true, imp_self, implies_true],
      by simp only [imp_self, implies_true],
      by
        intros s1 _ t
        rcases s1 with ⟨ ⟩
        <;> rcases t with ⟨ ⟩  | ⟨ ⟩ | ⟨ a,b, c⟩
        <;> simp
           ⟩⟩

/-- `progAlwaysFalse` is fair-empty: every run eventually stays in `halt`. -/
theorem progAlwaysFalse_isFairEmpty :
    (StatementToAutomaton progAlwaysFalse).IsFairEmpty := by
  intro r
  -- Unfold fair-emptiness: it suffices to show `¬ r.IsFair`.
  simp only [Run.IsFairEmpty, Run.IsUnfair]
  intro hFair
  rcases hFair 0 with ⟨k, hk, hkFair⟩
  rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk) with ⟨k', rfl⟩
  have hkHalt : r.f k'.succ = .halt := progAlwaysFalse_halts_from_one r k'
  -- But `.halt` is not a fair state (`F := s ≠ halt`).

  simp only [StatementToAutomaton, ne_eq, Nat.succ_eq_add_one, hkHalt, not_true_eq_false,
      decide_false, Bool.false_eq_true] at hkFair

private def alwaysTrueRun : Run (StatementToAutomaton progAlwaysTrue) where
  f := fun _ => .variableValues σ0
  is_init := rfl
  is_valid := fun _ => transitions.condTrue σ0 rfl

private lemma alwaysTrueRun_isFair : alwaysTrueRun.IsFair :=
  fun (n : Nat) => ⟨n + 1, by omega, by simp only [StatementToAutomaton, ne_eq, alwaysTrueRun,
    Nat.succ_eq_add_one, reduceCtorEq, not_false_eq_true, decide_true]⟩

/-- `progAlwaysTrue` is not fair-empty: there is a fair run that stays in the loop forever. -/
theorem progAlwaysTrue_not_isFairEmpty :
    ¬ (StatementToAutomaton progAlwaysTrue).IsFairEmpty :=
  fun (h : Automaton.IsFairEmpty) => h alwaysTrueRun alwaysTrueRun_isFair

/-- Setting the head of a nonempty vector really sets the head. -/
theorem head_set  {n : Nat} {T : Type} {x : T} {a : List.Vector T n.succ}: (a.set 0 x).head = x :=
    match a with
      | ⟨ _ :: _, _ ⟩ => rfl

-- set_option pp.explicit true in
-- set_option pp.instanceTypes true in
/-- A natural-valued ranking function certifying fair-emptiness of `StatementToAutomaton progCountUp`. -/
def progCountUp_rf: RankingFunction (StatementToAutomaton progCountUp) :=
  by
    let rank : ProgramState 100 1 → Nat
      | .halt => 0
      | .variableValues v => 100 - (v.head : Nat)
    refine ⟨rank, fun _ => True, ?_, ?_, ?_⟩
    · simp only [decide_true, imp_self, implies_true]
    · simp only [imp_self, implies_true]
    · intro s1 s2 hrel _
      cases hrel with
      | halt =>
          simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte,
            add_zero, le_refl, rank]
      | condFalse v _ =>
          simp only [ne_eq, reduceCtorEq, not_false_eq_true, decide_true, ↓reduceIte, zero_add,
            rank]
          omega
      | condTrue v hv =>
          have : v.head < 90 := by
            simp [progCountUp, Fin.ofNat_eq_cast, Fin.natCast_eq_last, Fin.last_zero,
              Fin.isValue, Nat.cast_ofNat, denoteType, List.Vector.get_zero,
              decide_eq_true_eq, getVar2] at hv
            simp [Functor.map, StateT.map] at hv
            exact hv
          have hx100 : (v.head : Nat) + 1 < 100 := by omega
          have hval : (@HAdd.hAdd (Fin (@OfNat.ofNat Nat (100) (instOfNatNat ( 100))))
          (Fin (@OfNat.ofNat Nat ( 100) (instOfNatNat (100))))
          (Fin (@OfNat.ofNat Nat ( 100) (instOfNatNat (100))))
          (@instHAdd (Fin (@OfNat.ofNat Nat ( 100) (instOfNatNat ( 100))))
            (@Fin.instAdd (@OfNat.ofNat Nat ( 100) (instOfNatNat ( 100)))))
          (@List.Vector.head (Fin (@OfNat.ofNat Nat ( 100) (instOfNatNat ( 100))))
            (@OfNat.ofNat Nat ( 0) (instOfNatNat (0))) v)
          (@Nat.cast (Fin (@OfNat.ofNat Nat (100) (instOfNatNat ( 100))))
            (@Fin.NatCast.instNatCast (@OfNat.ofNat Nat ( 100) (instOfNatNat ( 100)))
              progCountUp._proof_2)
            (@OfNat.ofNat Nat ( 1) (instOfNatNat ( 1))))) = (v.head : Nat) + 1 := by
            simp only [Fin.val_add, Fin.val_natCast, Nat.one_mod, Nat.mod_eq_of_lt hx100,
              Nat.add_left_cancel_iff]
          simp only [progCountUp, Fin.ofNat_eq_cast, Fin.natCast_eq_last, Fin.last_zero,
            Fin.isValue, Nat.cast_ofNat, bind_assoc, bind_pure_comp, map_pure,
            pure_bind, ne_eq, reduceCtorEq, not_false_eq_true, decide_true, ↓reduceIte, ge_iff_le,
            rank]
          simp only [bind, StateT.bind, List.Vector.get_zero,
          head_set, hval, Nat.reduceSubDiff]
          omega

/-- `progCountUp` is fair-empty (so its single-loop semantics halts). -/
theorem progCountUp_isFairEmpty2 :
    (StatementToAutomaton progCountUp).IsFairEmpty := finite_fairempty_eq_rankingfunction (S := ProgramState 100 1) ▸ ⟨ progCountUp_rf⟩

end ImperativeSingleLoopExamples
