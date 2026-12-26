"""Fold non-zero Pascal array lower bounds into base addresses for Borland:

    Ratings[Actor - 1]  ->  (Ratings - 1)[Actor]
"""
from __future__ import annotations

import re

from pas2bcc.cases import outer
from pas2bcc.loops import closing, masked

BASED = {
    "AIBuildBeforeCoverageFlagBytes": ("2",), "AIBuildBeforeCoverageFlags": ("2",), "AIBuildStateTablePtr": ("2",),
    "AIBuildStepCounters": ("2",), "AIBuildStepStates": ("2",), "AIChosenBuildingTablePtr": ("2",),
    "AIChosenCategories": ("2",), "AIChosenCategoryTablePtr": ("2",), "AIInitialRouteFlagBytes": ("2",),
    "AILevelingPhases": ("1",), "AIRedevelopmentTicks": ("1",), "AISampledTileOwners": ("1",),
    "AITargetHeights": ("1",), "AITaskStateTablePtr": ("2",), "AITaskWords[]": ("2",), "CalendarMonthLengths[]": ("1",), "AIWaitTicks": ("1",),
    "ActorCategoryCapacities": ("2",), "ActorLoanRequestFlags": ("1",), "AdvertisingLevels": ("1",),
    "BankruptcyEventIssued": ("1",), "BuildMenuVisibleRows": ("1",), "BuildingEvents": ("1",),
    "CandidatePointsPtr": ("2",), "CategoryValues": ("3",), "ChoiceCounts": ("9",), "ChoiceRotation": ("9",),
    "ChoiceVariants": ("9",), "ClassCapacityRatioScores": ("1",), "ClassOneOrTwoValueTotals": ("1",),
    "ClassZeroValueTotals": ("1",), "ControlBounds": ("1",), "FirstVisibleChoice": ("9",),
    "FootprintRouteQueues": ("2",), "HeadingCaption": ("1",), "HistoryGraphs": ("2",), "Items": ("1",),
    "ModeActivationButtonIndexBytes": ("6",), "ModeCaptions": ("9",), "MonthNames": ("1",),
    "OwnerMarkRectWords": ("1",), "PressedLayerAtlasBounds": ("16",), "Queues": ("2",),
    "RatingMarkRectWords": ("1",), "RatingMarkRects": ("1",), "Ratings": ("1",), "RenovationPeriods": ("1",),
    "RouteCandidateQueues": ("2",), "RouteStartCoordinates": ("2",), "RouteStartDirectionBytes": ("2",),
    "RouteStartPointsPtr": ("2",), "SabotageEvents": ("1",), "SearchSeedPointsPtr": ("2",),
    "SelectableCount": ("9",), "SelectedChoice": ("9",), "SoundReplayCountdowns": ("1",),
    "StatusMessagesPtr": ("1",), "UnusedActorValues": ("1",), "WeightedValueRatioAverages": ("1",),
    "WindowLabels": ("28", "FIRST_FINANCE_LABEL",),
}


def start_of(blank: str, end: int) -> int:
    """Where the operand that ends before a subscript starts."""
    k = end
    while True:
        if k > 0 and blank[k - 1] in ")]":
            depth = 0
            while k > 0:
                k -= 1
                depth += (blank[k] in ")]") - (blank[k] in "([")
                if depth == 0:
                    break
            if blank[k:k + 1] == "[":
                continue
        while k > 0 and re.match(r"\w", blank[k - 1:k]):
            k -= 1
        trimmed = blank[:k].rstrip(" \t\\\n")
        if trimmed.endswith("->"):
            k = len(trimmed[:-2].rstrip(" \t\\\n"))
        elif trimmed.endswith("."):
            k = len(trimmed[:-1].rstrip(" \t\\\n"))
        else:
            return k


def table_name(operand: str) -> str:
    """The last name of an operand, with `[]` for each subscript."""
    count = 0
    while operand.endswith("]"):
        depth = 0
        for k in range(len(operand) - 1, -1, -1):
            depth += (operand[k] == "]") - (operand[k] == "[")
            if depth == 0:
                break
        operand, count = operand[:k], count + 1
    name = re.search(r"(\w+)\)*$", operand)
    return name[1] + "[]" * count if name else ""


def spell_based(text: str) -> str:
    """Fold lower bounds from `BASED` (`[]` marks an earlier subscript) into table addresses."""
    blank = masked(text)
    edits: list[tuple[int, int, str]] = []
    for m in re.finditer(r"(?<=[\w)\]])\[", blank):
        end = closing(blank, m.start())
        last = re.search(r"\s(?:\\\s*)?- (\w+)$", blank[m.end():end])
        if last is None:
            continue
        prefix = blank[m.end():m.end() + last.start()]
        if not prefix.strip(" \t\n\\") or re.search(r"[?:,]|&&|\|\||==|!=|<<|>>|[|^&<>]", outer(prefix).replace("->", "")):
            continue
        start = start_of(blank, m.start())
        if last[1] in BASED.get(table_name(blank[start:m.start()]), ()):
            whole = blank[start] == "(" and closing(blank, start) == m.start() - 1
            place = m.start() - whole
            edits += [(start, start, "" if whole else "("), (place, place, f" - {last[1]}" + ("" if whole else ")")),
                      (m.end() + last.start(), end, "".join(re.findall(r"\\?\n", last[0])))]
    for start, end, new in sorted(edits, reverse=True):
        text = text[:start] + new + text[end:]
    return text
