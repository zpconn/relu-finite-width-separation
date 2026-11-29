-- Native theorem, lemma, proposition, definition, proof, and figure environments.
local function raw(s) return pandoc.RawBlock('latex', s) end
local function latex(inlines)
  return pandoc.write(pandoc.Pandoc{pandoc.Plain(inlines)}, 'latex-smart', {wrap_text='none'}):gsub('%s+$','')
end

local math_envs = {
  definition = true,
  lemma = true,
  proposition = true,
  corollary = true,
  remark = true,
}

function Div(el)
  if el.classes:includes('headline-theorem') then
    local n, title = el.attributes.number, el.attributes.title
    local opening = '\\begin{papertheorem}[{' .. title .. '}]\\checkstatement{' .. n .. '}' ..
        '\\label{' .. el.identifier .. '}\\label{theorem-' .. n .. '}' ..
        '\\bookmark[dest=papertheorem.' .. n .. ',level=2]{Theorem ' .. n .. '. ' .. title .. '}'
    el.content:insert(1, raw(opening))
    el.content:insert(raw('\\end{papertheorem}'))
    return el.content
  end
  for cls in pairs(math_envs) do
    if el.classes:includes(cls) then
      local title = el.attributes.title
      local opening = '\\begin{' .. cls .. '}'
      if title and title ~= '' then
        opening = opening .. '[{' .. title .. '}]'
      end
      if el.identifier and el.identifier ~= '' then
        opening = opening .. '\\label{' .. el.identifier .. '}'
      end
      el.content:insert(1, raw(opening))
      el.content:insert(raw('\\end{' .. cls .. '}'))
      return el.content
    end
  end
  if el.classes:includes('proof') then
    local title = el.attributes.title
    local opening = '\\begin{proof}'
    if title and title ~= '' then
      opening = opening .. '[{' .. title .. '}]'
    end
    el.content:insert(1, raw(opening))
    el.content:insert(raw('\\end{proof}'))
    return el.content
  end
end

function Figure(el)
  local image = el.content[1].content[1]
  assert(image.t == 'Image' and image.src:match('^figures/[%w-]+%.png$'), 'Unexpected figure asset')
  local cap = latex(el.caption.long[1].content)
  local n, title = cap:match('^Figure (%d+)%. (.*)$')
  assert(n and title,'Expected a numbered caption')
  return raw('\\begin{figure}[H]\\centering\n\\includegraphics[width=\\linewidth]{' .. image.src ..
      '}\n\\caption{' .. title .. '}\\label{figure-' .. n .. '}\n\\end{figure}')
end
